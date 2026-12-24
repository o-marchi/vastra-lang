(* Implementations of the prelude's `native` declarations. Their types are in
   prelude.vas; the type checker guarantees the arguments. *)

open Value

let wrong name =
  raise (Internal (Printf.sprintf "`%s` received arguments of the wrong type" name))

let fn name run = (name, Builtin { builtin_name = name; run })
let some v = Ctor ("Some", [ v ])
let none = Ctor ("None", [])
let ok v = Ctor ("Ok", [ v ])
let err e = Ctor ("Err", [ e ])
let option = function Some v -> some v | None -> none
let call f args = !apply f args

(* Things told apart as = does, but NaN is one thing. Those that aren't numbers or
   Strings share a bucket: = holds between maps whose keys are in another order. *)
module Things = Hashtbl.Make (struct
  type t = Value.t

  let equal a b =
    match (a, b) with Float x, Float y -> Float.equal x y | _ -> Value.equal a b

  let hash = function
    | (Int _ | Fixed _ | Float _ | Str _) as v -> Hashtbl.hash v
    | _ -> 0
end)
let truthy name = function Bool b -> b | _ -> wrong name

let arith name zop fop iop =
  fn name (function
    | [ Int a; Int b ] -> Int (zop a b)
    | [ Float a; Float b ] -> Float (fop a b)
    | [ Fixed (f, a); Fixed (_, b) ] -> Fixed (f, Num.wrap f (iop a b))
    | _ -> wrong name)

(* IEEE comparisons on floats; the total order elsewhere. *)
let compare name zop fop =
  fn name (function
    | [ Float a; Float b ] -> Bool (fop a b)
    | [ a; b ] -> Bool (zop (Value.compare a b) 0)
    | _ -> wrong name)

(* A whole number of any type, as an Int. *)
let whole name = function Int n -> n | Fixed (f, x) -> Num.to_z f x | _ -> wrong name

(* A Float's whole part, toward zero, as C's cast drops it. NaN and the
   infinities have none and give 0, decided here, since OCaml's own
   conversions differ between native code and JavaScript. *)
let truncated x = if Float.is_finite x then Z.of_float x else Z.zero

(* 0 divided by 0 is 0, for every number: the average of no scores is 0. *)
let divide a b = if b = 0. && a = 0. then 0. else a /. b

(* The quot and the mod of [a] by 0. *)
let by_zero a = if Z.equal (whole "by zero" a) Z.zero then some a else none

let int_div name op =
  fn name (function
    | [ a; b ] when Z.equal (whole name b) Z.zero -> by_zero a
    | [ Int a; Int b ] -> some (Int (op a b))
    | [ Fixed (f, a); b ] ->
        some (Fixed (f, Num.of_z f (op (Num.to_z f a) (whole name b))))
    | _ -> wrong name)

(* to-u8 to to-i32 wrap a whole number, as C's casts do, and clamp a
   Float to the type's range. *)
let convert f =
  let name = "to-" ^ String.lowercase_ascii (Num.name (Fixed f)) in
  let low, high = Num.range f in
  fn name (function
    | [ Float x ] -> Fixed (f, Num.of_z f (Z.max low (Z.min high (truncated x))))
    | [ v ] -> Fixed (f, Num.of_z f (whole name v))
    | _ -> wrong name)

(* A size or index as an OCaml int; numbers beyond int range saturate. *)
let small n =
  if Z.fits_int n then Z.to_int n else if Z.sign n > 0 then max_int else min_int

(* bit/: an Int has endless bits; a fixed-width type keeps its own. *)
let bitwise name zop iop =
  fn name (function
    | [ Int a; Int b ] -> Int (zop a b)
    | [ Fixed (f, a); Fixed (_, b) ] -> Fixed (f, Num.wrap f (iop a b))
    | _ -> wrong name)

(* Shifting left by n multiplies by 2^n and rounds down; right by n is left by
   -n. A fixed-width type keeps no bits past 32, whichever way it shifts. *)
let shift name direction =
  let by n x =
    if Z.sign n >= 0 then Z.shift_left x (small n) else Z.shift_right x (small (Z.neg n))
  in
  fn name (function
    | [ Int x; Int n ] -> Int (by (Z.mul direction n) x)
    | [ Fixed (f, x); Int n ] ->
        let n = Z.max (Z.of_int (-32)) (Z.min (Z.of_int 32) (Z.mul direction n)) in
        Fixed (f, Num.of_z f (by n (Num.to_z f x)))
    | _ -> wrong name)

let rounding name op = fn name (function [ Float f ] -> Float (op f) | _ -> wrong name)
let vector name f = fn name (function [ Vector v ] -> f v | _ -> wrong name)
let of_list l = Vector (Array.of_list l)
let uchars s = Array.to_list (Diagnostic.uchars s)

(* Does [sep] occur in [s] at [i]? (Without allocating.) *)
let matches_at s i sep =
  let rec go k = k = String.length sep || (s.[i + k] = sep.[k] && go (k + 1)) in
  go 0

let form_list v = Array.to_list (Array.map (function Form n -> n | _ -> wrong "form") v)

(* Natives a platform adds (the browser runtime adds vastra.http/get, ...). *)
let extra : (string * Value.t) list ref = ref []

(* Set by the program runner. *)
let program_args : string list ref = ref []
let exit_code = ref 0

(* How cli/exit ends the program: `vastra run` and built programs end
   then; at the prompt and in a page it only sets the status. *)
let ending = ref ignore

(* Where tasks print: stdout and stderr, unless the REPL's terminal shows it. *)
let print = ref print_endline
let print_error = ref prerr_endline
let run_task task k = match task with Task t -> t k | _ -> wrong "a task"

(* A task that copies what its function was given, unless it runs only once.
   [at_once t] is t for its only run, where t has just been made. *)
let newest = ref None

let rerun run =
  let t = Task (run false) in
  newest := Some (t, run);
  t

let at_once t =
  match !newest with
  | Some (made, run) when made == t ->
      newest := None;
      Task (run true)
  | _ -> t

(* par/: [| f 0; ...; f (n - 1) |]. A native build computes it on every
   core (Rt.parallel); [f] is pure, so the result is the same. *)
let parallel : (int -> (int -> Value.t) -> Value.t array) ref = ref Array.init
let cores = Domain.recommended_domain_count () (* 1 in JavaScript *)

(* task/one-by-one, one task after another, everywhere: tasks change names. *)
let tasks_in_turn tasks k =
  let results = Array.make (Array.length tasks) Unit in
  (* A task that finishes at once is followed from here, not from inside it, so
     the stack does not grow with the number of tasks (JavaScript's is small). *)
  let rec go i =
    if i = Array.length tasks then k (Vector results)
    else
      let running = ref true and finished = ref false in
      run_task tasks.(i) (fun v ->
          results.(i) <- v;
          if !running then finished := true else go (i + 1));
      running := false;
      if !finished then go (i + 1)
  in
  go 0

(* task/concurrent: each task starts when the one before has finished or
   waits for something outside the program, so tasks that wait, wait together.
   Each runs to the end, and it gives every value, in the tasks' order. A
   task that finishes at once returns here, so the stack stays flat. *)
let concurrent_tasks tasks k =
  let n = Array.length tasks in
  let values = Array.make n Unit and left = ref n in
  if n = 0 then k (Vector values)
  else
    Array.iteri
      (fun i task ->
        run_task task (fun v ->
            values.(i) <- v;
            decr left;
            if !left = 0 then k (Vector values)))
      tasks

(* task/race and task/first-of: the tasks start in order, each in a running
   of its own; the first to end gives its value, and the others stop. One
   that ends at once leaves the rest unstarted, so in a tie the first written
   wins. A vector races in one loop, so a long one doesn't deepen the stack. *)
let race_tasks tasks k =
  let outer = !current in
  let runnings = Array.map (fun _ -> running ()) tasks in
  let forget = Array.map (fun r -> waiting outer (fun () -> stop r)) runnings in
  let ended = ref false in
  Array.iteri
    (fun i task ->
      if not !ended then
        within runnings.(i) (fun () ->
            run_task task (fun result ->
                if not !ended then (
                  ended := true;
                  Array.iter (fun f -> f ()) forget;
                  Array.iter stop runnings;
                  within outer (fun () -> k result)))))
    tasks

(* later: the task runs in a running of its own, which only `stop` or the
   program's end stops. When it ends, the handler gets its value and
   runs as the program's, as a handler does. *)
let later task handler =
  Task
    (fun k ->
      let r = running () in
      within r (fun () ->
          run_task task (fun result ->
              within program (fun () -> run_task (handler result) ignore)));
      k (Running r))

(* The error kinds, whatever the platform's wording (OCaml's, or Node's under js_of_ocaml). *)
let file_error message =
  let says part = Util.contains (String.lowercase_ascii message) part in
  if says "no such file" || says "enoent" then Ctor ("vastra.file/NotFound", [])
  else if says "permission denied" || says "eacces" then
    Ctor ("vastra.file/PermissionDenied", [])
  else Ctor ("vastra.file/Other", [ Str message ])

let pad name side =
  fn name (function
    | [ Str s; Int n ] ->
        let missing = max 0 (small n - List.length (uchars s)) in
        let fill = String.make missing ' ' in
        Str (if side = `Left then fill ^ s else s ^ fill)
    | _ -> wrong name)

let entropy = lazy (Random.State.make_self_init ())

(* Waits on something outside the program that [finished] tells has ended,
   looking every hundredth of a second, so the program's other tasks and
   timers go on meanwhile. Gives what calls it off. *)
let poll finished ended =
  let timer = ref ignore in
  let rec look () =
    match finished () with Some v -> ended v | None -> timer := Clock.after 0.01 look
  in
  look ();
  fun () -> !timer ()

(* What a request answers, natively: the curl program puts it into files. Its outcome
   is the answer {status, headers, body}, header names lowercase and a repeated one's
   values joined with ", ", with the URL it redirects to, if any; or why there is
   none. Gives what stops curl. *)
let answered meth url headers text ended =
  let file suffix = Filename.temp_file "vastra" suffix in
  let sent = file ".sent"
  and given = file ".given"
  and body = file ".body"
  and head = file ".head"
  and code = file ".code"
  and why = file ".why" in
  let read f =
    try In_channel.with_open_bin f In_channel.input_all with Sys_error _ -> ""
  in
  let write f text = Out_channel.with_open_bin f (fun oc -> output_string oc text) in
  let clean () =
    List.iter
      (fun f -> try Sys.remove f with Sys_error _ -> ())
      [ sent; given; body; head; code; why ]
  in
  (* curl reads the headers from a file, as others can see what a program is run with.
     "x;" is a header with no value; "x:" leaves out one that curl adds itself. *)
  let header (k, v) = if v = "" then k ^ ";" else k ^ ": " ^ v in
  let typed = List.mem_assoc "content-type" headers in
  let left_out = "expect:" :: (if typed then [] else [ "content-type:" ]) in
  write sent (String.concat "\n" (left_out @ List.map header headers));
  Option.iter (write given) text;
  let out = Unix.openfile code [ O_WRONLY; O_TRUNC ] 0o600
  and errs = Unix.openfile why [ O_WRONLY; O_TRUNC ] 0o600 in
  let curl =
    [ "curl"; "-sS"; "--proto"; "=http,https"; "-H"; "@" ^ sent; "-o"; body; "-D"; head ]
    @ [ "-w"; "%{http_code} %{redirect_url}" ]
    @ (if meth = "HEAD" then [ "--head" ] else [ "-X"; meth ])
    @ (if text <> None || List.mem meth [ "POST"; "PUT"; "PATCH" ] then
         [ "--data-binary"; "@" ^ given ]
       else [])
    @ [ "--"; url ]
  in
  let pid =
    try Some (Unix.create_process "curl" (Array.of_list curl) Unix.stdin out errs)
    with Unix.Unix_error _ -> None
  in
  Unix.close out;
  Unix.close errs;
  let answer () =
    (* After an interim answer, as 100 Continue, the last block of headers is the
       answer's. *)
    let blocks = Str.split (Str.regexp "\r?\n\r?\n") (read head) in
    let lines =
      match List.rev blocks with
      | last :: _ -> List.tl (String.split_on_char '\n' last)
      | [] -> []
    in
    let header d line =
      match String.index_opt line ':' with
      | Some i ->
          let k = String.lowercase_ascii (String.trim (String.sub line 0 i)) in
          let v = String.trim (String.sub line (i + 1) (String.length line - i - 1)) in
          let v = match List.assoc_opt k d with Some old -> old ^ ", " ^ v | None -> v in
          (k, v) :: List.remove_assoc k d
      | None -> d
    in
    (* By name, as a page's fetch lists them. *)
    let headers = List.sort Stdlib.compare (List.fold_left header [] lines) in
    let headers = List.map (fun (k, v) -> entry (Str k) (Str v)) headers in
    let status, moved =
      match String.split_on_char ' ' (read code) with
      | [ (("301" | "302" | "303" | "307" | "308") as s); url ] -> (int_of_string s, url)
      | s :: _ -> (int_of_string s, "")
      | [] -> (0, "")
    in
    let answer =
      Record
        [|
          ("status", Int (Z.of_int status));
          ("headers", Vector (Array.of_list headers));
          ("body", Str (if meth = "HEAD" then "" else read body));
        |]
    in
    Ok (status, moved, answer)
  in
  match pid with
  | None ->
      clean ();
      ended (Error "there is no curl program to make requests with");
      ignore
  | Some pid ->
      let ended_ outcome =
        clean ();
        ended outcome
      in
      let finished () =
        match Unix.waitpid [ WNOHANG ] pid with
        | 0, _ -> None
        | _, WEXITED 0 -> Some (answer ())
        | _ -> Some (Error (String.trim (read why)))
      in
      let stop = poll finished ended_ in
      fun () ->
        stop ();
        (try
           Unix.kill pid Sys.sigterm;
           ignore (Unix.waitpid [] pid)
         with Unix.Unix_error _ -> ());
        clean ()

(* https://example.com:8080, of a URL there. *)
let origin url =
  if Str.string_match (Str.regexp "[^:/]+://[^/?#]*") url 0 then
    String.lowercase_ascii (Str.matched_string url)
  else ""

(* A request, as a page's fetch makes it: its answer, or a vastra.http/Error. It goes
   where it is sent on to: as a GET after a 303, or a POST's 301 or 302, and without
   what says who asks to another server. curl's own -L would repeat a DELETE there. *)
let request meth url headers text ended =
  let stop = ref ignore in
  let network why =
    let message = Printf.sprintf "cannot reach %s: %s" url why in
    ended (Error (Ctor ("vastra.http/NetworkError", [ Str message ])))
  in
  let rec go hops meth at headers text =
    stop :=
      answered meth at headers text (function
        | Error why -> network why
        | Ok (_, moved, _) when moved <> "" && hops = 20 -> network "too many redirects"
        | Ok (status, moved, _) when moved <> "" ->
            let get =
              (status = 303 && meth <> "HEAD") || (status < 303 && meth = "POST")
            in
            let elsewhere = origin at <> origin moved in
            let goes (k, _) =
              (get && String.starts_with ~prefix:"content-" k)
              || (elsewhere && List.mem k [ "authorization"; "cookie" ])
            in
            let headers = List.filter (fun h -> not (goes h)) headers in
            if get then go (hops + 1) "GET" moved headers None
            else go (hops + 1) meth moved headers text
        | Ok (status, _, answer) when status >= 200 && status < 300 -> ended (Ok answer)
        | Ok (status, _, answer) ->
            ended
              (Error (Ctor ("vastra.http/BadStatus", [ Int (Z.of_int status); answer ]))))
  in
  let sendable (k, v) =
    Str.string_match (Str.regexp "[a-z0-9_!#$%&*+.^|~-]+$") k 0
    && String.for_all (fun c -> c = '\t' || (c >= ' ' && c <= '~')) v
  in
  (match List.find_opt (fun h -> not (sendable h)) headers with
  | Some (k, _) -> network (Printf.sprintf "the header %s can't be sent" k)
  | None -> go 0 meth url headers text);
  fun () -> !stop ()

(* What is typed into the terminal and not yet read, up to the end of input. *)
let typed = Buffer.create 256
let input_ended = ref false

(* The next line typed, without its end, or None at the end of input. *)
let read_line ended =
  let line () =
    let s = Buffer.contents typed in
    match String.index_opt s '\n' with
    | Some i ->
        Buffer.clear typed;
        Buffer.add_string typed (String.sub s (i + 1) (String.length s - i - 1));
        let l = String.sub s 0 i in
        let l = if String.ends_with ~suffix:"\r" l then String.sub l 0 (i - 1) else l in
        Some (some (Str l))
    | None when !input_ended ->
        Buffer.clear typed;
        Some (if s = "" then none else some (Str s))
    | None -> None
  in
  let chunk = Bytes.create 4096 in
  let finished () =
    match line () with
    | Some v -> Some v
    | None -> (
        match Unix.select [ Unix.stdin ] [] [] 0. with
        | [], _, _ -> None
        | _ ->
            let n = Unix.read Unix.stdin chunk 0 (Bytes.length chunk) in
            if n = 0 then input_ended := true else Buffer.add_subbytes typed chunk 0 n;
            line ())
  in
  poll finished ended

let all =
  [
    arith "+" Z.add ( +. ) Int32.add;
    arith "-" Z.sub ( -. ) Int32.sub;
    arith "*" Z.mul ( *. ) Int32.mul;
    fn "/" (function [ Float a; Float b ] -> Float (divide a b) | _ -> wrong "/");
    fn "macro/negate" (function
      | [ Int n ] -> Int (Z.neg n)
      | [ Float x ] -> Float (Float.neg x)
      | [ Fixed (f, x) ] -> Fixed (f, Num.wrap f (Int32.neg x))
      | _ -> wrong "-");
    int_div "quot" Z.ediv;
    int_div "mod" Z.erem;
    fn "=" (function [ a; b ] -> Bool (Value.equal a b) | _ -> wrong "=");
    compare "<" ( < ) ( < );
    compare ">" ( > ) ( > );
    compare "<=" ( <= ) ( <= );
    compare ">=" ( >= ) ( >= );
    (* Floats ignore NaN, and -0.0 is below 0.0, as C23's fmaximum_num. *)
    fn "max" (function
      | [ Float a; Float b ] -> Float (Float.max_num a b)
      | [ a; b ] -> if Value.compare a b >= 0 then a else b
      | _ -> wrong "max");
    fn "min" (function
      | [ Float a; Float b ] -> Float (Float.min_num a b)
      | [ a; b ] -> if Value.compare a b <= 0 then a else b
      | _ -> wrong "min");
    fn "not" (function [ Bool b ] -> Bool (not b) | _ -> wrong "not");
    fn "to-float" (function
      | [ v ] -> Float (Z.to_float (whole "to-float" v))
      | _ -> wrong "to-float");
    fn "to-int" (function
      | [ Float x ] -> Int (truncated x)
      | [ v ] -> Int (whole "to-int" v)
      | _ -> wrong "to-int");
    bitwise "bit/and" Z.logand Int32.logand;
    bitwise "bit/or" Z.logor Int32.logor;
    bitwise "bit/xor" Z.logxor Int32.logxor;
    fn "bit/not" (function
      | [ Int x ] -> Int (Z.lognot x)
      | [ Fixed (f, x) ] -> Fixed (f, Num.wrap f (Int32.lognot x))
      | _ -> wrong "bit/not");
    shift "bit/shift-left" Z.one;
    shift "bit/shift-right" Z.minus_one;
    rounding "round" Float.round;
    rounding "floor" Float.floor;
    rounding "ceil" Float.ceil;
    rounding "truncate" Float.trunc;
    rounding "sqrt" Float.sqrt;
    rounding "float/single" (fun x -> Int32.float_of_bits (Int32.bits_of_float x));
    fn "abs" (function
      | [ Int n ] -> Int (Z.abs n)
      | [ Float x ] -> Float (Float.abs x)
      | [ Fixed (f, x) ] -> Fixed (f, if Num.signed f then Num.wrap f (Int32.abs x) else x)
      | _ -> wrong "abs");
    fn "to-string" (function [ v ] -> Str (to_display v) | _ -> wrong "to-string");
    fn "pr-str" (function [ v ] -> Str (to_string v) | _ -> wrong "pr-str");
    fn "string-append" (function
      | [ Str a; Str b ] -> Str (a ^ b)
      | _ -> wrong "string-append");
    ("unit", Unit);
    (* Vectors *)
    vector "count" (fun v -> Int (Z.of_int (Array.length v)));
    vector "empty?" (fun v -> Bool (Array.length v = 0));
    fn "conj" (function
      | [ Vector v; x ] -> Vector (Array.append v [| x |])
      | _ -> wrong "conj");
    fn "cons" (function
      | [ x; Vector v ] -> Vector (Array.append [| x |] v)
      | _ -> wrong "cons");
    fn "vector/concat" (function
      | [ Vector a; Vector b ] -> Vector (Array.append a b)
      | _ -> wrong "concat");
    fn "nth" (function
      | [ Vector v; Int i ] ->
          option
            (if Z.sign i >= 0 && Z.lt i (Z.of_int (Array.length v)) then
               Some v.(Z.to_int i)
             else None)
      | _ -> wrong "nth");
    vector "first" (fun v -> option (if Array.length v > 0 then Some v.(0) else None));
    fn "take" (function
      | [ Int n; Vector v ] ->
          Vector (Array.sub v 0 (max 0 (min (Array.length v) (small n))))
      | _ -> wrong "take");
    fn "drop" (function
      | [ Int n; Vector v ] ->
          let n = max 0 (min (Array.length v) (small n)) in
          Vector (Array.sub v n (Array.length v - n))
      | _ -> wrong "drop");
    fn "range" (function
      | [ Int a; Int b ] ->
          of_list
            (List.init (max 0 (small (Z.sub b a))) (fun i -> Int (Z.add a (Z.of_int i))))
      | _ -> wrong "range");
    fn "repeat" (function
      | [ Int n; x ] -> Vector (Array.make (max 0 (small n)) x)
      | _ -> wrong "repeat");
    (* The copy it may take, the call is given (Copies). *)
    fn "buffer" (function [ (Vector _ as v) ] -> v | _ -> wrong "buffer");
    fn "map" (function
      | [ f; Vector v ] -> Vector (Array.map (fun x -> call f [ x ]) v)
      | _ -> wrong "map");
    fn "par/map" (function
      | [ f; Vector v ] -> Vector (!parallel (Array.length v) (fun i -> call f [ v.(i) ]))
      | _ -> wrong "par/map");
    fn "map-indexed" (function
      | [ f; Vector v ] ->
          Vector (Array.mapi (fun i x -> call f [ Int (Z.of_int i); x ]) v)
      | _ -> wrong "map-indexed");
    fn "filter" (function
      | [ f; Vector v ] ->
          of_list
            (List.filter (fun x -> truthy "filter" (call f [ x ])) (Array.to_list v))
      | _ -> wrong "filter");
    fn "par/filter" (function
      | [ f; Vector v ] ->
          let keep = !parallel (Array.length v) (fun i -> call f [ v.(i) ]) in
          of_list
            (List.filteri (fun i _ -> truthy "par/filter" keep.(i)) (Array.to_list v))
      | _ -> wrong "par/filter");
    fn "remove" (function
      | [ f; Vector v ] ->
          of_list
            (List.filter
               (fun x -> not (truthy "remove" (call f [ x ])))
               (Array.to_list v))
      | _ -> wrong "remove");
    fn "reduce" (function
      | [ f; init; Vector v ] -> Array.fold_left (fun acc x -> call f [ acc; x ]) init v
      | _ -> wrong "reduce");
    fn "par/reduce" (function
      | [ f; empty; Vector v ] ->
          (* Halving: the first half, then the rest. The halves of the top
             levels go to [parallel], until they are about n / cores long. *)
          let rec tree lo hi =
            if hi - lo = 1 then v.(lo)
            else
              let mid = lo + ((hi - lo) / 2) in
              let half i = if i = 0 then tree lo mid else tree mid hi in
              let halves =
                if (hi - lo) * cores > Array.length v then !parallel 2 half
                else [| half 0; half 1 |]
              in
              call f [ halves.(0); halves.(1) ]
          in
          if Array.length v = 0 then empty else tree 0 (Array.length v)
      | _ -> wrong "par/reduce");
    vector "sort" (fun v -> of_list (List.stable_sort Value.compare (Array.to_list v)));
    fn "sort-by" (function
      | [ key; before; Vector v ] ->
          let keyed = List.map (fun x -> (call key [ x ], x)) (Array.to_list v) in
          let order (a, _) (b, _) =
            if truthy "sort-by" (call before [ a; b ]) then -1
            else if truthy "sort-by" (call before [ b; a ]) then 1
            else 0
          in
          of_list (List.map snd (List.stable_sort order keyed))
      | _ -> wrong "sort-by");
    vector "frequencies" (fun v ->
        let counts = Things.create 16 and order = Dynarray.create () in
        let count x =
          match Things.find_opt counts x with
          | Some n -> incr n
          | None ->
              let n = ref 1 in
              Things.add counts x n;
              Dynarray.add_last order (x, n)
        in
        Array.iter count v;
        let counted (x, n) = entry x (Int (Z.of_int !n)) in
        Vector (Dynarray.to_array (Dynarray.map counted order)));
    fn "result/partition" (function
      | [ Vector v ] ->
          let pick tag =
            of_list
              (List.filter_map
                 (function Ctor (t, [ x ]) when t = tag -> Some x | _ -> None)
                 (Array.to_list v))
          in
          Record [| ("ok", pick "Ok"); ("err", pick "Err") |]
      | _ -> wrong "result/partition");
    (* Tasks: [run] does the work and calls back with its value. *)
    fn "task/succeed" (function
      | [ v ] -> Task (fun k -> k v)
      | _ -> wrong "task/succeed");
    fn "task/map" (function
      | [ Task t; f ] -> Task (fun k -> t (fun v -> k (call f [ v ])))
      | _ -> wrong "task/map");
    fn "task/and-then" (function
      | [ Task t; f ] -> Task (fun k -> t (fun v -> run_task (call f [ v ]) k))
      | _ -> wrong "task/and-then");
    fn "task/one-by-one" (function
      | [ Vector tasks ] -> Task (fun k -> tasks_in_turn tasks k)
      | _ -> wrong "task/one-by-one");
    fn "task/concurrent" (function
      | [ Vector tasks ] -> Task (fun k -> concurrent_tasks tasks k)
      | _ -> wrong "task/concurrent");
    fn "task/race" (function
      | [ a; b ] -> Task (fun k -> race_tasks [| a; b |] k)
      | _ -> wrong "task/race");
    fn "task/first-of" (function
      | [ Vector [||] ] -> Task (fun k -> k none)
      | [ Vector tasks ] -> Task (fun k -> race_tasks tasks (fun v -> k (some v)))
      | _ -> wrong "task/first-of");
    fn "macro/later" (function
      | [ task; handler ] -> later task (fun o -> call handler [ o ])
      | _ -> wrong "macro/later");
    fn "macro/later-dropping" (function
      | [ task ] -> later task (fun _ -> Task (fun k -> k Unit))
      | _ -> wrong "macro/later-dropping");
    (* In a built program, [place] is what it says of where this call is. *)
    fn "result/or-stop" (function
      | Ctor ("Ok", [ v ]) :: _ -> Task (fun k -> k v)
      | Ctor ("Err", [ e ]) :: describe :: place ->
          Task
            (fun _ ->
              let text = function Str s -> s | _ -> wrong "result/or-stop" in
              let said = List.map text (call describe [ e ] :: place) in
              Diagnostic.fail
                (Diagnostic.make Runtime Diagnostic.nowhere (String.concat "" said)))
      | _ -> wrong "result/or-stop");
    fn "stop" (function
      | [ Running r ] ->
          stop r;
          Unit
      | _ -> wrong "stop");
    ("task/ended", Running { stopped = true; waits = Hashtbl.create 0 });
    (* Files, the console and the command line (modules vastra.file, vastra.console, vastra.cli). *)
    fn "vastra.file/read-text" (function
      | [ Str path ] ->
          Task
            (fun k ->
              k
                (match In_channel.with_open_bin path In_channel.input_all with
                | s when String.is_valid_utf_8 s -> ok (Str s)
                | _ ->
                    err
                      (Ctor
                         ("vastra.file/Other", [ Str "the file is not valid UTF-8 text" ]))
                | exception Sys_error m -> err (file_error m)))
      | _ -> wrong "read-text");
    fn "vastra.file/write-text" (function
      | [ Str path; Str text ] ->
          Task
            (fun k ->
              k
                (match
                   Out_channel.with_open_bin path (fun oc -> output_string oc text)
                 with
                | () -> ok Unit
                | exception Sys_error m -> err (file_error m)))
      | _ -> wrong "write-text");
    fn "vastra.console/print" (function
      | [ Str s ] ->
          Task
            (fun k ->
              !print s;
              k Unit)
      | _ -> wrong "print");
    ("vastra.console/read-line", Task (fun k -> wait read_line k));
    fn "vastra.http/fields*" (function
      | [ Record fields ] ->
          let rec field (k, v) =
            match v with
            | Ctor ("None", []) -> None
            | Ctor ("Some", [ v ]) -> field (k, v)
            | v -> Some (entry (Str k) (Str (to_display v)))
          in
          Vector (Array.of_seq (Seq.filter_map field (Array.to_seq fields)))
      | _ -> wrong "fields*");
    fn "vastra.http/escaped*" (function
      | [ Str s ] ->
          let char = function
            | ('A' .. 'Z' | 'a' .. 'z' | '0' .. '9' | '-' | '_' | '.' | '~') as c ->
                String.make 1 c
            | c -> Printf.sprintf "%%%02X" (Char.code c)
          in
          Str (String.concat "" (List.map char (List.of_seq (String.to_seq s))))
      | _ -> wrong "escaped*");
    fn "vastra.http/send*" (function
      | [ Str meth; Str url; Vector headers; text ] ->
          let add given (k, v) =
            let k = String.lowercase_ascii k in
            let v = match v with Str v -> v | _ -> wrong "send*" in
            List.remove_assoc k given @ [ (k, v) ]
          in
          let headers = Array.fold_left add [] (Json.by_key headers) in
          let text = match text with Ctor ("Some", [ Str s ]) -> Some s | _ -> None in
          Task
            (fun k ->
              wait (request meth url headers text) (function
                | Ok answer -> k (ok answer)
                | Error e -> k (err e)))
      | _ -> wrong "send*");
    (* Told a written type, the body is decoded to it: a body that isn't JSON,
       and JSON of the wrong shape, are both BadBody. *)
    fn "vastra.http/decoded*" (function
      | [ task ] -> task
      | [ Opaque (Json.Shape shape); Task t ] ->
          let bad why = err (Ctor ("vastra.http/BadBody", [ Str why ])) in
          let decoded = function
            | Ctor ("Ok", [ Record answer ]) -> (
                let text = match field "body" answer with Str s -> s | _ -> "" in
                match Json.parse text with
                | Ctor ("Ok", [ j ]) -> (
                    match Json.decode shape j with
                    | Ctor ("Err", [ Str why ]) -> bad why
                    | decoded -> decoded)
                | Ctor (_, [ Str why ]) -> bad ("not JSON: " ^ why)
                | _ -> wrong "decoded*")
            | failed -> failed
          in
          Task (fun k -> t (fun asked -> k (decoded asked)))
      | _ -> wrong "decoded*");
    fn "vastra.console/print-error" (function
      | [ Str s ] ->
          Task
            (fun k ->
              !print_error s;
              k Unit)
      | _ -> wrong "print-error");
    ("vastra.clock/now", Task (fun k -> k (Float (Unix.gettimeofday ()))));
    ("vastra.clock/elapsed", Task (fun k -> k (Float (Clock.elapsed ()))));
    (* The platform's randomness, made once and drawn from for each seed. *)
    ( "vastra.random/seed",
      Task
        (fun k ->
          let bits = Random.State.bits32 (Lazy.force entropy) in
          k (Record [| ("state", Fixed (Num.U32, bits)) |])) );
    (* NaN is not more than zero either: it returns at once. *)
    fn "vastra.clock/sleep" (function
      | [ Float s ] ->
          Task
            (fun k ->
              if s > 0. then wait (fun ended -> Clock.after s (fun () -> ended Unit)) k
              else k Unit)
      | _ -> wrong "sleep");
    ( "vastra.cli/args",
      Task (fun k -> k (of_list (List.map (fun a -> Str a) !program_args))) );
    fn "vastra.cli/exit" (function
      | [ Int n ] ->
          Task
            (fun k ->
              exit_code := small n;
              !ending ();
              k Unit)
      | _ -> wrong "exit");
    (* A child of html, as the elements and text it puts in its place. *)
    fn "vastra.html/child" (fun args ->
        let rec child = function
          | Str s -> [ Ctor ("vastra.html/Text", [ Str s ]) ]
          | Vector items -> List.concat_map child (Array.to_list items)
          | element -> [ element ]
        in
        match args with [ v ] -> of_list (child v) | _ -> wrong "child");
    fn "vastra.json/parse" (function [ Str s ] -> Json.parse s | _ -> wrong "parse");
    fn "vastra.json/decode" (function
      | [ Opaque (Json.Shape shape); j ] -> Json.decode shape j
      | [ j ] -> ok j
      | _ -> wrong "decode");
    fn "vastra.json/encode" (function
      | [ v ] -> Str (Json.encode v)
      | _ -> wrong "encode");
    (* Forms: code as data, for macros. *)
    fn "form/view" (function
      | [ Form n ] -> (
          let forms items = Vector (Array.of_list (List.map (fun i -> Form i) items)) in
          match n.form with
          | Int i | Hex i -> Ctor ("IntView", [ Int i ])
          | Float f -> Ctor ("FloatView", [ Float f ])
          | Bool b -> Ctor ("BoolView", [ Bool b ])
          | Str s -> Ctor ("StringView", [ Str s ])
          | Symbol s -> Ctor ("SymbolView", [ Str (Reader.written s) ])
          | Keyword k -> Ctor ("KeywordView", [ Str k ])
          | List items -> Ctor ("ListView", [ forms items ])
          | Vector items -> Ctor ("VectorView", [ forms items ])
          | Map entries ->
              Ctor
                ("MapView", [ forms (List.concat_map (fun (k, v) -> [ k; v ]) entries) ]))
      | _ -> wrong "form/view");
    fn "form/string" (function
      | [ Str s ] -> Form (made (Str s))
      | _ -> wrong "form/string");
    fn "form/int" (function [ Int i ] -> Form (made (Int i)) | _ -> wrong "form/int");
    fn "form/symbol" (function
      | [ Str s ] -> Form (made (Symbol s))
      | _ -> wrong "form/symbol");
    fn "form/list" (function
      | [ Vector v ] -> Form (made (List (form_list v)))
      | _ -> wrong "form/list");
    fn "form/vector" (function
      | [ Vector v ] -> Form (made (Vector (form_list v)))
      | _ -> wrong "form/vector");
    fn "form/map" (function
      | [ Vector v ] ->
          let rec pairs = function k :: v :: rest -> (k, v) :: pairs rest | _ -> [] in
          Form (made (Map (pairs (form_list v))))
      | _ -> wrong "form/map");
    fn "form/at" (function
      | [ Form built; Form { span; mark; _ } ] -> Form { built with span; mark }
      | _ -> wrong "form/at");
    fn "gensym" (function
      | [ Str base ] ->
          incr gensyms;
          let name = Reader.Symbol (Reader.own_name (base ^ "\001") !gensyms) in
          Form { (made name) with mark = None }
      | _ -> wrong "gensym");
    (* Strings: lengths and padding count Unicode characters. *)
    fn "string/length" (function
      | [ Str s ] -> Int (Z.of_int (List.length (uchars s)))
      | _ -> wrong "string/length");
    fn "string/split" (function
      | [ Str s; Str sep ] when sep <> "" ->
          let n = String.length sep in
          let rec go start i acc =
            if i + n > String.length s then
              List.rev (String.sub s start (String.length s - start) :: acc)
            else if matches_at s i sep then
              go (i + n) (i + n) (String.sub s start (i - start) :: acc)
            else go start (i + 1) acc
          in
          of_list (List.map (fun p -> Str p) (go 0 0 []))
      | [ Str s; Str _ ] -> of_list [ Str s ]
      | _ -> wrong "string/split");
    fn "string/lines" (function
      | [ Str s ] ->
          let lines = String.split_on_char '\n' s in
          let lines =
            match List.rev lines with "" :: rest -> List.rev rest | _ -> lines
          in
          of_list
            (List.map
               (fun l ->
                 Str
                   (if String.ends_with ~suffix:"\r" l then
                      String.sub l 0 (String.length l - 1)
                    else l))
               lines)
      | _ -> wrong "string/lines");
    fn "string/join" (function
      | [ Str sep; Vector v ] ->
          Str
            (String.concat sep
               (Array.to_list
                  (Array.map (function Str s -> s | _ -> wrong "string/join") v)))
      | _ -> wrong "string/join");
    fn "string/trim" (function
      | [ Str s ] -> Str (String.trim s)
      | _ -> wrong "string/trim");
    fn "string/blank?" (function
      | [ Str s ] -> Bool (String.trim s = "")
      | _ -> wrong "string/blank?");
    fn "string/to-int" (function
      | [ Str s ] ->
          let digits =
            if String.starts_with ~prefix:"-" s then String.sub s 1 (String.length s - 1)
            else s
          in
          option
            (if digits <> "" && String.for_all (fun c -> c >= '0' && c <= '9') digits then
               Some (Int (Z.of_string s))
             else None)
      | _ -> wrong "string/to-int");
    pad "string/pad-left" `Left;
    pad "string/pad-right" `Right;
    fn "string/fixed" (function
      | [ Float f; Int d ] when Float.is_finite f ->
          Str (Printf.sprintf "%.*f" (max 0 (min 100 (small d))) f)
      | [ Float f; Int _ ] -> Str (Util.float_to_string f)
      | _ -> wrong "string/fixed");
    fn "string/hex" (function
      | [ Int n ] -> Str (Z.format "%x" n)
      | [ Fixed (f, x) ] ->
          let bits = Num.bits f in
          let digits = Printf.sprintf "%%0%dx" (bits / 4) in
          Str (Z.format digits (Z.extract (Z.of_int32 x) 0 bits))
      | _ -> wrong "string/hex");
  ]
  @ List.map convert Num.fixed
