(* What compiled programs (see Compile) call at run time. *)

open Value

let internal message = raise (Internal message)

let apply f args =
  match f with
  | Builtin b -> b.run args
  | Keyword k -> (
      match args with
      | [ Record fields ] -> field k fields
      | _ -> internal "a keyword applied to something that is not a map")
  | _ -> internal "calling a value that is not a function"

let get key = function
  | Record fields -> field key fields
  | _ -> internal "reading a key from a value that is not a map"

let truth = function Bool b -> b | _ -> internal "if condition is not a Bool"
let fn name run = Builtin { builtin_name = name; run }
let constructor name = fn name (fun args -> Ctor (name, args))

(* Typed code holds a value as OCaml's own type for it, and takes it out of a
   Value.t where the two meet. *)
let int = function Int n -> n | _ -> internal "expected an Int"
let float = function Float x -> x | _ -> internal "expected a Float"
let str = function Str s -> s | _ -> internal "expected a String"
let items = function Vector a -> a | _ -> internal "expected a vector"

(* A fixed width's bits as an int: a U32 read unsigned, the others signed. *)
let fixed (f : Num.fixed) = function
  | Fixed (_, x) -> if f = U32 then Int32.to_int x land 0xFFFF_FFFF else Int32.to_int x
  | _ -> internal "expected a fixed-width integer"

let wrap (f : Num.fixed) x =
  match f with
  | U8 -> x land 0xFF
  | U16 -> x land 0xFFFF
  | U32 -> x land 0xFFFF_FFFF
  | I8 -> (x lsl 55) asr 55
  | I16 -> (x lsl 47) asr 47
  | I32 -> (x lsl 31) asr 31

let fixed_value f x = Fixed (f, Int32.of_int x)

(* A window's pixels as a native view gives them, which the window reads as they are. *)
type Value.opaque += Pixels of int array
let fixed_of_z f n = wrap f (Int32.to_int (Num.of_z f n))

(* [i] as an index into [n] elements, or -1 outside them. *)
let index i n =
  if Z.fits_int i then
    let i = Z.to_int i in
    if i >= 0 && i < n then i else -1
  else -1

(* An Int going to OCaml, whose ints have 63 bits. *)
let to_ocaml_int n =
  if Z.fits_int n then Z.to_int n
  else
    Diagnostic.fail
      (Diagnostic.make Runtime Diagnostic.nowhere
         ("an Int too big for OCaml's int went to OCaml: " ^ Z.to_string n))

let ocaml_int v = to_ocaml_int (int v)

(* What an OCaml value a program calls raises stops the program, saying so. *)
let ocaml_raised path e =
  Diagnostic.fail
    (Diagnostic.make Runtime Diagnostic.nowhere
       (path ^ " raised " ^ Printexc.to_string e))

let none = Ctor ("None", [])
let some v = Ctor ("Some", [ v ])
let nth box a i = match index i (Array.length a) with -1 -> none | i -> some (box a.(i))
let filter keep a = Array.of_list (List.filter keep (Array.to_list a))
let range a b =
  Array.init (max 0 (Builtins.small (Z.sub b a))) (fun i -> Z.add a (Z.of_int i))

let sorted compare a =
  let b = Array.copy a in
  Array.stable_sort compare b;
  b

let int_div op a b =
  if Z.equal b Z.zero then Builtins.by_zero (Int a) else some (Int (op a b))

let quot_int a b = int_div Z.ediv a b
let mod_int a b = int_div Z.erem a b

let remainder a b =
  let r = a mod b in
  if r < 0 then r + abs b else r

let fixed_div op f a b =
  if b = 0 then Builtins.by_zero (fixed_value f a)
  else some (fixed_value f (wrap f (op a b)))

let quot_fixed f a b = fixed_div (fun a b -> (a - remainder a b) / b) f a b
let mod_fixed f a b = fixed_div remainder f a b

(* bit/shift-left ([dir] 1) and bit/shift-right ([dir] -1), as Builtins.shift. *)
let shift_int dir x n =
  let n = Z.mul dir n in
  if Z.sign n >= 0 then Z.shift_left x (Builtins.small n)
  else Z.shift_right x (Builtins.small (Z.neg n))

let shift_fixed f dir x n =
  let n = Z.to_int (Z.max (Z.of_int (-32)) (Z.min (Z.of_int 32) (Z.mul dir n))) in
  wrap f (if n >= 0 then x lsl n else x asr -n)

(* The orders a program's maps were written in: a map prints its keys so. *)
let orders = Hashtbl.create 16
let written = Dynarray.create ()
let ordering = Mutex.create ()

let order keys =
  Mutex.protect ordering (fun () ->
      match Hashtbl.find_opt orders keys with
      | Some i -> i
      | None ->
          let i = Dynarray.length written in
          Dynarray.add_last written keys;
          Hashtbl.add orders keys i;
          i)

let record o fields =
  let keys = Array.of_list (Dynarray.get written o) in
  Record (Array.map (fun k -> (k, List.assoc k fields)) keys)

let fields = function
  | Record fields ->
      let fields = Array.to_list fields in
      (order (List.map fst fields), fields)
  | _ -> internal "expected a map"

(* A top-level expression: in a program its task runs, and the next line
   waits for it to end; otherwise its value is shown. *)
let show_mode = ref false
let names = ref [] (* qualified → as typed in the program's file *)

let top ~runs value ty next =
  match value with
  | Task t when runs && not !show_mode -> t (fun _ -> next ())
  | v ->
      let name n = Option.value (List.assoc_opt n !names) ~default:n in
      if !show_mode then print_endline (to_string ~name v ^ " : " ^ ty);
      next ()

(* Ends the process; a page keeps running, so its own acts only on failures. *)
let ends : (int -> unit) ref = ref (fun code -> exit code)

(* The program ends after its last line, and what it started stops with it:
   what is waiting never goes on. *)
let finish () = !ends !Builtins.exit_code

(* A definition's @ at the top level: its task runs, and the definition
   waits for its value, as the next line does. *)
let now value next =
  match value with
  | Task run -> run next
  | _ -> internal "running a definition's value that is not a task"

(* Storage a call keeps for its next. A function that gives back nothing its
   lets hold, as Compile finds from the types, is done with their values when
   it returns: its next call makes them again in the same records and vectors.
   Each place in the program that makes one keeps, in order, what it made while
   a let's value was being made, each domain its own; a call marks where each
   place is and goes back there when it returns, so a call inside it keeps its
   own after them. *)
type kept = {
  mutable made : Obj.t array array;
  mutable spot : int array;
  mutable taking : bool;
}

let first = { made = [||]; spot = [||]; taking = false }

(* The program's places, before it runs. *)
let places n =
  first.made <- Array.make n [||];
  first.spot <- Array.make n 0

let kept =
  Domain.DLS.new_key (fun () ->
      if Domain.is_main_domain () then first
      else
        let n = Array.length first.spot in
        { made = Array.make n [||]; spot = Array.make n 0; taking = false })

(* Parts of par/ calls running: until one does, only the main domain runs the
   program, and takes its own without asking which domain it is on. *)
let shared = Atomic.make 0
let mine () = if Atomic.get shared = 0 then first else Domain.DLS.get kept
let mark () = Array.copy (mine ()).spot
let back m = Array.blit m 0 (mine ()).spot 0 (Array.length m)

let taking now f =
  let k = mine () in
  let was = k.taking in
  k.taking <- now;
  let v = f () in
  k.taking <- was;
  v

(* What place [i] made at this step the last time, or 0 for nothing. *)
let take i =
  let k = mine () in
  if not k.taking then Obj.repr 0
  else
    let s = k.spot.(i) in
    k.spot.(i) <- s + 1;
    if s < Array.length k.made.(i) then k.made.(i).(s) else Obj.repr 0

(* [v], made anew at place [i], kept for the next time. *)
let keep i v =
  let k = mine () in
  if k.taking then (
    let s = k.spot.(i) - 1 in
    if s >= Array.length k.made.(i) then (
      let more = Array.make (max 8 (2 * s)) (Obj.repr 0) in
      Array.blit k.made.(i) 0 more 0 (Array.length k.made.(i));
      k.made.(i) <- more);
    k.made.(i).(s) <- Obj.repr v);
  v

(* What a window's view makes while it draws, kept for its next frame: a view
   changes nothing, and the window copies its pixels at once, so nothing made
   then is still held when it ends. Each place keeps, in order, what it made in
   the frame before; only the main domain draws. *)
let drawn = ref [||] and drawn_spot = ref [||] and drawing = ref false
let draws n = drawn := Array.make n [||]; drawn_spot := Array.make n 0

let draw f =
  Array.fill !drawn_spot 0 (Array.length !drawn_spot) 0;
  drawing := true;
  Fun.protect ~finally:(fun () -> drawing := false) f

(* What place [i] made at this step of the frame before, or 0 for nothing. *)
let take_drawn i =
  if not (!drawing && Domain.is_main_domain ()) then Obj.repr 0
  else
    let s = !drawn_spot.(i) in
    !drawn_spot.(i) <- s + 1;
    if s < Array.length !drawn.(i) then !drawn.(i).(s) else Obj.repr 0

(* [v], made anew at place [i] as a view draws, kept for its next frame. *)
let keep_drawn i v =
  if !drawing && Domain.is_main_domain () then (
    let s = !drawn_spot.(i) - 1 in
    if s >= Array.length !drawn.(i) then (
      let more = Array.make (max 8 (2 * s)) (Obj.repr 0) in
      Array.blit !drawn.(i) 0 more 0 (Array.length !drawn.(i));
      !drawn.(i) <- more);
    !drawn.(i).(s) <- Obj.repr v);
  v

(* par/ on every core. The domains live across calls, since starting them
   costs too much in a frame loop. A caller waiting for its parts runs queued
   ones meanwhile, so a par/ inside a part never waits for a free domain. *)
let lock = Mutex.create ()
let changed = Condition.create ()
let jobs : (unit -> unit) Queue.t = Queue.create ()
let cores = Builtins.cores

let rec work () : unit =
  Mutex.lock lock;
  while Queue.is_empty jobs do
    Condition.wait changed lock
  done;
  let job = Queue.pop jobs in
  Mutex.unlock lock;
  job ();
  work ()

let domains = lazy (List.init (cores - 1) (fun _ -> Domain.spawn work))

(* One part per core, each a run of indices; the first part's exception wins,
   as the first element's would one at a time. *)
let parallel n f =
  let parts = min n cores in
  if parts <= 1 then Array.init n f
  else (
    Lazy.force domains |> ignore;
    (* The first element makes the array, of the type the elements are (flat
       for Floats). *)
    let results = Array.make n (f 0) and failures = Array.make parts None in
    let left = ref parts in
    let part p () =
      (try
         for i = max 1 (p * n / parts) to ((p + 1) * n / parts) - 1 do
           results.(i) <- f i
         done
       with e -> failures.(p) <- Some e);
      Mutex.lock lock;
      decr left;
      Condition.broadcast changed;
      Mutex.unlock lock
    in
    Mutex.lock lock;
    (* A queued part may run where another call's let is being made: it takes
       nothing that call kept. *)
    Atomic.incr shared;
    for p = 1 to parts - 1 do
      Queue.push (fun () -> taking false (part p)) jobs
    done;
    Condition.broadcast changed;
    Mutex.unlock lock;
    part 0 ();
    Mutex.lock lock;
    while !left > 0 do
      if Queue.is_empty jobs then Condition.wait changed lock
      else
        let job = Queue.pop jobs in
        Mutex.unlock lock;
        job ();
        Mutex.lock lock
    done;
    Mutex.unlock lock;
    Atomic.decr shared;
    Array.iter (Option.iter raise) failures;
    results)

let par_map f a = parallel (Array.length a) (fun i -> f a.(i))

let main ?(exit = Stdlib.exit) body =
  Value.apply := apply;
  (Builtins.parallel := fun n f -> parallel n f);
  Builtins.program_args := List.tl (Array.to_list Sys.argv);
  ends := exit;
  (Builtins.ending := fun () -> !ends !Builtins.exit_code);
  (* Natively the timers run until the last line ends the program; JavaScript
     runs its own. *)
  match
    body ();
    Clock.run ()
  with
  | () -> ()
  | exception Diagnostic.Error d ->
      prerr_endline (Diagnostic.render d "" "");
      exit 1
  | exception Internal m ->
      prerr_endline (Diagnostic.render (Diagnostic.bug Diagnostic.nowhere m) "" "");
      exit 1
  | exception Stack_overflow ->
      prerr_endline
        "runtime error: evaluation is nested too deeply (native stack exhausted)";
      exit 1
