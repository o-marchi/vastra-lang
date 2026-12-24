(* Copies: where set and update would write a vector or a map in place, and
   where they copy it, because something can still see the old value. Worked
   out for every vector and map, after inference, with the types it wrote on
   the code: each write and call it sees says where it copies, and the build
   lists the copies.

   A value is followed through the names and keys that hold it. A write waits
   on the old value: whatever sees it later, on the same branches and at a key
   the write changed, makes the write copy, and with nothing seeing it, the
   write is in place. What a write gives is a new value, holding what wasn't
   written as the old one does. *)

open Ast
module Ids = Map.Make (Int)

(* What a function's value may be a part of: a parameter, what a name of the
   file's state holds as the function is called, or what it holds after; or, in
   one made inside another, a value of that one. *)
type from = Param of int | Name of string | After of string | Captured of int

(* What is at some keys of a value a function leaves: a part of one of these, by
   the keys to it, a value the function made, or one held elsewhere. *)
type part = Of of (from * string list) | Made | Elsewhere of string

(* A value a function leaves, in what it gives back or in a name of the state:
   it may be a part of what it found, by keys, a value it made, or one held
   elsewhere ([outer]); [parts], what is at its keys; and [inside], why its keys
   may hold what is held elsewhere, where [parts] don't say. *)
type left = {
  gives : (from * string list) list;
  made : bool;
  outer : string option;
  parts : (string list * part) list;
  inside : string option;
}

(* A parameter read once the file's state may have changed: which, the keys to
   the part read, whether all it holds is read too, and the part of the state
   written, by its name and keys, or None for what a function that isn't known
   here may write. *)
type late = (int * string list * bool) * (string * string list) option

(* What a function does with what it is given, as its callers need it: the
   parameters it writes, and the names of the state, by the keys to the part
   written; whether it calls a function that isn't known here, one it is given
   or another, which may write any name; what it reads [late]; its [result]; what
   it leaves in each name it [sets]; the parameters it keeps where keys don't
   lead, as in a vector; and, for a function that waits, all its parameters, which
   the task it gives holds until it runs: [later]. *)
type summary = {
  writes : (from * string list) list;
  calls : acting;
  late : late list;
  result : left;
  sets : (string * left) list;
  keeps : int list;
  later : int list;
}

let empty = { gives = []; made = false; outer = None; parts = []; inside = None }

let nothing =
  {
    writes = [];
    calls = Never;
    late = [];
    result = empty;
    sets = [];
    keeps = [];
    later = [];
  }

(* All [n] arguments, read late. *)
let all_late n = List.init n (fun i -> ((i, [], true), None))

(* A function the checker can't see into, given [n] arguments, is taken to
   write them, and to give them back or a new value. *)
let unknown n =
  let all = List.init n (fun i -> (Param i, [])) in
  let result = { empty with gives = all; made = true } in
  { nothing with writes = all; calls = Always; late = all_late n; result }

let sorted l = List.sort_uniq compare l
let both x y = sorted (x @ y)

let either_left a b =
  let first x y = if x = None then y else x in
  {
    gives = both a.gives b.gives;
    made = a.made || b.made;
    outer = first a.outer b.outer;
    parts = both a.parts b.parts;
    inside = first a.inside b.inside;
  }

let join a b =
  let set sets (x, l) =
    let l = Option.fold (List.assoc_opt x sets) ~none:l ~some:(either_left l) in
    (x, l) :: List.remove_assoc x sets
  in
  {
    writes = both a.writes b.writes;
    calls = max a.calls b.calls;
    late = both a.late b.late;
    result = either_left a.result b.result;
    sets = List.sort compare (List.fold_left set a.sets b.sets);
    keeps = both a.keeps b.keeps;
    later = both a.later b.later;
  }

(* Those of [parts] that are a parameter's, by its place, or a name's. *)
let params_in parts =
  List.filter_map (function Param i, p -> Some (i, p) | _ -> None) parts

let names_in parts =
  List.filter_map (function Name x, p -> Some (x, p) | _ -> None) parts

(* The parameters a function leaves in what keeps them after the call. *)
let kept_by s =
  let stored (_, l) =
    l.gives @ List.filter_map (function _, Of part -> Some part | _ -> None) l.parts
  in
  s.keeps @ List.map fst (params_in (List.concat_map stored s.sets))

(* The same, with those in what it gives back. *)
let kept_or_given s = kept_by { s with sets = ("", s.result) :: s.sets }

(* What a task that can run again copies first, each time, of what its function
   was given: the parts it writes, by keys, and all of what it keeps or gives
   back, which others may write from then on. *)
let reruns s =
  let whole = sorted (kept_or_given s) in
  let written (i, p) = if List.mem i whole then None else Some (i, p, false) in
  List.map (fun i -> (i, [], true)) whole
  @ List.filter_map written (params_in s.writes)

(* What a function does where the task it gives may run later, and again. What that
   leaves is no part of what the function was given, which it copied. *)
let stored s =
  let given = function Param _, _ -> true | _ -> false in
  let again l =
    let part = function at, Of from when given from -> (at, Made) | p -> p in
    let lent, gives = List.partition given l.gives in
    { l with gives; made = l.made || lent <> []; parts = List.map part l.parts }
  in
  if s.later = [] then s
  else
    {
      s with
      writes = List.filter (fun w -> not (given w)) s.writes;
      late = [];
      result = again s.result;
      sets = List.map (fun (x, l) -> (x, again l)) s.sets;
      keeps = s.later;
      later = [];
    }

(* What a global name is: a function worked out, one known by its type (a
   native, or the prelude's), or a value the file holds. *)
type global = Worked of summary | Typed of Types.t | Held

(* A native does what its type allows: it reads what it is given, writes and
   keeps it only through the functions it is given, [given], as they do with
   theirs, and gives back an argument of its result's type or a value it
   makes. Where that type is inside another, as in a vector, what it gives
   may be held there. Also gives the arguments whose elements it writes. *)
let by_type name (ty : Types.t) (given : summary option list) =
  match ty with
  | Fun (params, ret, _) ->
      let ret = match ret with Con ("Task", [ a ]) -> a | r -> r in
      let rec occurs v : Types.t -> bool = function
        | Gen u -> u = v
        | Con (_, ts) -> List.exists (occurs v) ts
        | Fun (ps, r, _) -> List.exists (occurs v) (r :: ps)
        | Record r -> occurs v r
        | Row_extend (_, t, r) -> occurs v t || occurs v r
        | _ -> false
      in
      let data =
        List.filter
          (fun (_, p) -> match p with Types.Fun _ -> false | _ -> true)
          (List.mapi (fun j p -> (j, p)) params)
      in
      let top v =
        List.filter_map (fun (j, p) -> if p = Types.Gen v then Some j else None) data
      in
      let inner v =
        List.filter_map
          (fun (j, p) -> if p <> Types.Gen v && occurs v p then Some j else None)
          data
      in
      (* What the functions given do with what this one gives them, by type. *)
      let fns =
        List.concat
          (List.mapi
             (fun j p ->
               match (p, List.nth_opt given j) with
               | Types.Fun (fps, fret, _), s ->
                   let s =
                     match s with Some (Some s) -> s | _ -> unknown (List.length fps)
                   in
                   let var k =
                     match List.nth_opt fps k with Some (Types.Gen v) -> [ v ] | _ -> []
                   in
                   [ (s, var, fret = ret) ]
               | _ -> [])
             params)
      in
      let writes =
        List.concat_map
          (fun (s, var, _) ->
            List.concat_map
              (fun (k, path) ->
                List.concat_map
                  (fun v -> List.map (fun j -> (Param j, path)) (top v))
                  (var k))
              (params_in s.writes))
          fns
      in
      let spread =
        List.concat_map
          (fun (s, var, _) ->
            List.concat_map
              (fun (k, _) -> List.concat_map inner (var k))
              (params_in s.writes))
          fns
      in
      let keeps =
        List.concat_map
          (fun (j, p) ->
            match p with Types.Gen v when p <> ret && occurs v ret -> [ j ] | _ -> [])
          data
        @ List.concat_map
            (fun (s, var, _) ->
              List.concat_map (fun k -> List.concat_map top (var k)) (kept_by s))
            fns
      in
      let held = Printf.sprintf "what `%s` was given holds it" name in
      let gives, outer =
        match ret with
        | Gen v ->
            ( List.map (fun j -> (Param j, [])) (top v),
              if inner v = [] then None else Some held )
        | _ -> ([], None)
      in
      let theirs = List.filter (fun (_, _, same) -> same) fns in
      let first f =
        List.fold_left (fun a (s, _, _) -> if a = None then f s else a) None theirs
      in
      let outer = if outer = None then first (fun s -> s.result.outer) else outer in
      ( {
          nothing with
          writes;
          calls = (if fns = [] then Never else When_given);
          late = (if fns = [] then [] else all_late (List.length params));
          result =
            {
              gives;
              made = gives = [];
              outer;
              parts = [];
              inside = first (fun s -> s.result.inside);
            };
          keeps = List.sort_uniq compare keeps;
        },
        List.sort_uniq compare spread )
  | _ -> (nothing, [])

(* A value the checker follows. *)
type value = {
  origins : (from * string list) option list;
      (* what it may be a part of, and the keys to it, or None if made here *)
  base : int option; (* what it was written from *)
  mutable fields : (string * int) list;
  held : int list; (* what a function made inside holds from outside *)
  reads : int list; (* and what the names of the state it reads hold as it is made *)
  members : int list; (* a value that may be any of these *)
  mutable outer : string option; (* why each write of it copies: what holds it unseen *)
  inside : string option; (* the same, for what its keys hold *)
  branch : (int * int) option; (* what a branch of the if or match numbered gave *)
  mutable buffer : bool; (* never copied: a copy of it is an error *)
}

(* A name in scope: a value, or a function made inside, with the value it is. *)
type entry = Val of int | Local of summary * int

(* A copy the build lists: the write, and what it copies and why. *)
type listed = { at : Reader.span; says : string }

let is_buffer = function Some (Types.Con ("Buffer", _)) -> true | _ -> false

(* A parameter written (Buffer a): the function's promise. *)
let written_buffer (p : binding) =
  match p.written with
  | Some { form = List ({ form = Symbol "Buffer"; _ } :: _); _ } -> true
  | _ -> false

let rec at_key (ty : Types.t) k =
  match ty with
  | Record r -> at_key r k
  | Row_extend (k', t, r) -> if k = k' then Some t else at_key r k
  | _ -> None

let element : Types.t option -> Types.t option = function
  | Some (Con (("Vector" | "Buffer"), [ a ])) -> Some a
  | _ -> None

let typed (e : expr) = match e.typed with Type t -> Some t | _ -> None

(* A value of these types holds no vector or map. *)
let scalar = function
  | Some (Types.Con (("Int" | "Float" | "String" | "Bool" | "Unit" | "U32"), [])) -> true
  | _ -> false

(* Code on one line, cut to fit the list. *)
let short s =
  let words =
    String.split_on_char ' ' (String.map (fun c -> if c = '\n' then ' ' else c) s)
  in
  let s = String.concat " " (List.filter (( <> ) "") words) in
  let rec cut i = if i > 0 && Char.code s.[i] land 0xC0 = 0x80 then cut (i - 1) else i in
  if String.length s <= 50 then s else String.sub s 0 (cut 47) ^ "…"

(* A part of [root], by the steps to it, as the list names it. *)
let render (root, steps) =
  if steps = [] then root else Printf.sprintf "(get %s %s)" root (String.concat " " steps)

(* Why a copy is made where [x] reads the old value after the write. *)
let still x = Printf.sprintf "`%s` still holds it" x

(* The copies a top-level form places; for a function, what it does; and
   where the file's state may hold what is held elsewhere. [global] says
   what a global name is; [state], for a name of the file's state, the keys
   to what its value may share, and why; [keys], those to each vector and map
   its type says it holds; [key], the name the code that runs gives it; [line]
   and [text] read the source. *)
let top ~global ~state ~keys ~key ~line ~text (t : top) =
  let heap = Dynarray.create () in
  let get = Dynarray.get heap in
  let origins_of a = List.filter_map Fun.id (get a).origins in
  (* [id], and all that [next] leads to from it, once each. *)
  let all next id =
    let seen = Hashtbl.create 8 in
    let rec go found id =
      if Hashtbl.mem seen id then found
      else (
        Hashtbl.add seen id ();
        List.fold_left go (id :: found) (next id))
    in
    List.rev (go [] id)
  in
  (* The values [id] may be. *)
  let atoms id =
    List.filter (fun a -> (get a).members = []) (all (fun a -> (get a).members) id)
  in
  (* Whether the state's names hold what the code being worked out makes of them:
     it is the form's own, not in a function made there. *)
  let own = ref false in
  let make ?(origins = [ None ]) ?base ?(state = false) ?(fields = []) ?(held = [])
      ?(reads = []) ?(members = []) ?outer ?inside ?branch () =
    let from = List.map get (Option.fold base ~none:[] ~some:atoms) in
    (* What a write gives is what was written, but a copy is no part of the state,
       unless a name of the [state] holds it after. *)
    let still v = function
      | Some (Name _, _) when (v.outer <> None || not !own) && not state -> None
      | Some (Captured _, _) when not state -> None
      | origin -> origin
    in
    let origins =
      if from = [] then origins
      else sorted (List.concat_map (fun v -> List.map (still v) v.origins) from)
    and buffer = List.exists (fun v -> v.buffer) from in
    Dynarray.add_last heap
      { origins; base; fields; held; reads; members; outer; inside; branch; buffer };
    Dynarray.length heap - 1
  in
  let plain = make () in
  (* One of [vs], which is what they all are, on whatever branch. *)
  let rec bare v = match (get v).members with [ m ] -> bare m | _ -> v in
  let union = function
    | [ v ] -> v
    | vs -> (
        match List.sort_uniq compare (List.map bare vs) with
        | [ v ] -> v
        | _ -> make ~members:vs ())
  in
  (* [id] where the checker's type says Buffer: a buffer from then on. *)
  let mark id =
    List.iter (fun a -> if a <> plain then (get a).buffer <- true) (atoms id)
  in
  let promise ty id = if is_buffer ty then mark id in
  (* What [xs] are, for each member of [v], kept to its branch. *)
  let like v xs =
    if (get v).branch = None then union xs else make ~members:xs ?branch:(get v).branch ()
  in
  (* The branches taken where code is being worked out, innermost first, and
     how many ifs and matches have been. A write waits on the branches it is
     in, and only what is seen on them can see it. *)
  let now = ref [] and branched = ref 0 in
  let meets p q =
    List.for_all
      (fun (k, i) -> Option.fold (List.assoc_opt k q) ~none:true ~some:(( = ) i))
      p
  in
  (* The copies placed, by the write, where it copies, and what it copies as
     named in the list: an expression and the keys into it; the writes
     waiting, by value; the parameters, and values from outside, kept unseen;
     what the function being worked out reads from outside, and its own value
     for each; and what the functions made do. Each write and call seen, by
     where it is, is told where it copies. *)
  let copies = ref (Hashtbl.create 16) and waited = ref [] and kept = ref [] in
  (* The copies of buffers, each an error, and the buffer calls, whose own copy
     is the one asked for. *)
  let refused = Hashtbl.create 4 and asked = Hashtbl.create 4 in
  (* What a line reads before an @ that comes after it, each with that @. *)
  let early = ref [] in
  (* The vectors a branch would let go, with the writes that ask, and those
     writes something read after, or that a working out didn't let ask. *)
  let probed = ref [] and spoilt = Hashtbl.create 4 in
  let captured = ref [] and fns = Hashtbl.create 16 and seen = Hashtbl.create 64 in
  (* What the @ being worked out runs: a task made there, which runs once. *)
  let running = ref None in
  (* [v] inside the function being worked out, whose values start at [begun]. One
     from outside it, the function holds and may be called again: writing it
     copies. *)
  let begun = ref 0 in
  let here v =
    if v = plain || v >= !begun then v
    else
      match List.assoc_opt v !captured with
      | Some mine -> mine
      | None ->
          let outer = "a function that can be called again holds it" in
          let mine = make ~origins:[ Some (Captured v, []) ] ~outer () in
          if List.exists (fun a -> (get a).buffer) (atoms v) then mark mine;
          captured := (v, mine) :: !captured;
          mine
  in
  (* Told afresh once in each working out: code made from one node, as
     (+ a b c) is made of two calls, shares what it is told. *)
  let tell (e : expr) =
    let told (x : expr) = x.copies == e.copies in
    if not (List.exists told (Hashtbl.find_all seen e.span)) then (
      e.copies := Some [];
      Hashtbl.add seen e.span e)
  in
  let copy ?of_ ((at, where, root, steps) as w) why =
    (match of_ with
    | Some id
      when List.exists (fun a -> (get a).buffer) (atoms id)
           && not (where = Arg (0, []) && Hashtbl.mem asked at) ->
        Hashtbl.replace refused w
          (Printf.sprintf "`%s` is a buffer, and %s would copy it, as %s"
             (render (root, steps)) (short (text at)) why)
    | _ -> ());
    if not (Hashtbl.mem !copies w) then Hashtbl.add !copies w why;
    List.iter
      (fun (e : expr) ->
        match !(e.copies) with
        | Some cs when not (List.mem where cs) -> e.copies := Some (where :: cs)
        | _ -> ())
      (Hashtbl.find_all seen at)
  in
  (* A write that asks whether a vector can go copies nothing: the answer is no. *)
  let copy ?of_ w why =
    match w with _, Gone _, _, _ -> Hashtbl.replace spoilt w () | _ -> copy ?of_ w why
  in
  (* The values held so far, newest first, with what held them before. *)
  let holds = ref [] in
  (* What [id] holds at key [k]: what its old value holds there, unless written;
     else a value found now, held as [id] is. *)
  let rec field id k =
    let v = get id in
    match List.assoc_opt k v.fields with
    | Some f -> f
    | None ->
        let f =
          match v with
          | { members = _ :: _ as ms; _ } -> like id (List.map (fun m -> field m k) ms)
          | { base = Some b; inside = None; _ } -> field b k
          | _ ->
              let at = Option.map (fun (i, p) -> (i, p @ [ k ])) in
              let outer = if v.outer = None then v.inside else v.outer in
              make ~origins:(List.map at v.origins) ?outer ()
        in
        v.fields <- (k, f) :: v.fields;
        f
  in
  let path id p = List.fold_left field id p in
  (* What [id] holds at each key known, those of its old value included. *)
  let fields_of id =
    let next a =
      let v = get a in
      v.members @ if v.inside = None then Option.to_list v.base else []
    in
    List.concat_map (fun a -> List.map fst (get a).fields) (all next id)
    |> List.sort_uniq compare
    |> List.map (fun k -> (k, field id k))
  in
  (* What [id] may be, each with the branches it can only be on. *)
  let atoms_on id =
    let known = Hashtbl.create 8 in
    let rec go on id =
      let v = get id and was = Hashtbl.find_opt known id in
      let on = Option.to_list v.branch @ on in
      let on = Option.fold was ~none:on ~some:(List.filter (fun b -> List.mem b on)) in
      if was <> Some on then (
        Hashtbl.replace known id on;
        List.iter (go on) v.members)
    in
    go [] id;
    List.map (fun a -> (a, Hashtbl.find known a)) (atoms id)
  in
  (* [id] and all it may be on the branches [on], and with [deep] what that holds. *)
  let reach ?(on = []) ?(deep = true) id =
    let next a =
      let v = get a in
      if not (meets on (Option.to_list v.branch)) then []
      else if deep && v.members = [] then
        List.map snd (fields_of a) @ v.held @ v.reads
      else v.members
    in
    all next id
  in
  (* What the function being worked out does to the state: the parts it may have
     written so far, by the branches it did so on; and what it calls and reads
     late, as in a summary. *)
  let written = ref [] and calls = ref Never and late = ref [] in
  (* What the tasks made there may give of the state's: a part, by its name and
     keys, as it is when one runs. *)
  let lent = ref [] in
  let wrote on part =
    let known = Option.value (List.assoc_opt on !written) ~default:[] in
    if not (List.mem part known) then
      written := (on, part :: known) :: List.remove_assoc on !written
  in
  (* [id] seen at [span], at [key] or whole, and with [deep] what it holds: the
     writes waiting on it there, on the branches it is seen on, copy. *)
  let see ?why ?key ?(deep = false) st span id =
    let why = Option.value why ~default:(lazy (still (short (text span)))) in
    let params a = params_in (origins_of a) in
    let on st p =
      let seen (_, p', keys) =
        p = p' && match (key, keys) with Some k, Some ks -> List.mem k ks | _ -> true
      in
      let changed = Option.value (List.assoc_opt p !written) ~default:[] in
      let one st a =
        let read (i, keys) = List.map (fun x -> ((i, keys, deep), x)) changed in
        late := List.concat_map read (params a) @ !late;
        match Ids.find_opt a st with
        | None -> st
        | Some ws ->
            let copied, waiting = List.partition seen ws in
            List.iter (fun (w, _, _) -> copy ~of_:a w (Lazy.force why)) copied;
            if waiting = [] then Ids.remove a st else Ids.add a waiting st
      in
      if meets p !now then List.fold_left one st (reach ~on:p ~deep id) else st
    in
    let branches a =
      List.map (fun (_, p, _) -> p) (Option.value (Ids.find_opt a st) ~default:[])
      @ if params a = [] then [] else List.map fst !written
    in
    List.fold_left on st (sorted (List.concat_map branches (reach ~deep id)))
  in
  let see_all ?why st span id = see ?why ~deep:true st span id in
  let see_each st xs vs =
    List.fold_left2 (fun st (x : expr) v -> see_all st x.span v) st xs vs
  in
  (* [id], and all it holds, now held where the checker doesn't follow. *)
  let hold why id =
    List.iter
      (fun a ->
        let v = get a in
        if a <> plain && v.members = [] && v.outer = None then (
          holds := (a, v.outer) :: !holds;
          v.outer <- Some why);
        let keep = function
          | ((Param _ | Captured _) as x), _ -> kept := x :: !kept
          | _ -> ()
        in
        List.iter keep (origins_of a))
      (reach id)
  in
  (* A write [w] of [id], at [keys] or whole: a copy now if something unseen
     holds it, else waiting for anything to see the old value there. A function
     made inside runs at any time, so what it writes of the state copies. *)
  let holds_now x = Printf.sprintf "the file's `%s` holds it" x in
  let wait ?keys st w id =
    let by_call = match w with _, State _, _, _ -> true | _ -> false in
    List.fold_left
      (fun st (a, on) ->
        let names = names_in (origins_of a) in
        match ((get a).outer, names) with
        | _ when a = plain -> st
        | Some why, _ ->
            copy ~of_:a w why;
            st
        | None, (x, _) :: _ when not (!own || by_call) ->
            copy ~of_:a w (holds_now (Value.unqualified x));
            st
        | None, _ ->
            waited := (a, w) :: !waited;
            List.iter (fun part -> wrote (on @ !now) (Some part)) names;
            let ws = Option.value (Ids.find_opt a st) ~default:[] in
            Ids.add a ((w, on @ !now, keys) :: ws) st)
      st (atoms_on id)
  in
  (* Where branch [b] of [bs] starts, each vector of numbers bound here that
     another branch names: a write of it waits there, asking whether [b] lets
     it go. Anything that sees it after says no, [b] naming it included, as
     does a write already waiting on it, whose value may share it, or its
     being part of what the function is given, whose caller may only lend it. *)
  let let_go scope bs (b : expr) st =
    let rec vectors (e : expr) =
      match (e.kind, typed e) with
      | Var x, Some (Types.Con (("Vector" | "Buffer"), [ Con (n, []) ]))
        when Num.is_name n && n <> "Int" ->
          [ x ]
      | _ -> List.concat_map vectors (Ast.children e)
    in
    let unheld a =
      let real ((_, where, _, _), _, _) = match where with Gone _ -> false | _ -> true in
      params_in (origins_of a) = []
      && not (List.exists real (Option.value (Ids.find_opt a st) ~default:[]))
    in
    List.fold_left
      (fun st x ->
        let w = (b.span, Gone x, x, []) in
        match List.assoc_opt x scope with
        | Some (Val v) when v >= !begun && List.for_all unheld (atoms v) ->
            tell b;
            probed := (b, x, w) :: !probed;
            wait st w v
        | Some (Val _) ->
            Hashtbl.replace spoilt w ();
            st
        | _ -> st)
      st
      (List.sort_uniq compare (List.concat_map vectors (List.filter (( != ) b) bs)))
  in
  (* The same, through a value of type [ty]: a key whose type says Buffer holds
     one. *)
  let typed_path ty id p =
    fst
      (List.fold_left
         (fun (id, ty) k ->
           let ty = Option.bind ty (fun t -> at_key t k) and f = field id k in
           promise ty f;
           (f, ty))
         (id, ty) p)
  in
  (* The file's state in the form's own code, [own]: each name read or set!
     there, as shown, and what it holds now. Elsewhere, in a function made
     there, the state is read as that function runs: it holds what each name
     it reads holds as it is made, and one that may change the state may do
     so at any time from then on. *)
  let memos = ref [] in
  let inside_reads = ref [] and inside_changes = ref false and shares = ref [] in
  let shared x = List.sort compare (Option.value (state x) ~default:[]) in
  let first x =
    let v = make ~origins:[ Some (Name x, []) ] () in
    List.iter (fun (p, why) -> (get (path v p)).outer <- Some why) (shared x);
    v
  in
  let memo x shown =
    match List.assoc_opt x !memos with
    | Some (_, v) -> v
    | None ->
        let v = first x in
        memos := (x, (shown, v)) :: !memos;
        v
  in
  let holds_of x = memo x (Value.unqualified x) in
  (* Each part of [id], with the keys to it from [p]. *)
  let rec keyed p id =
    let under a = List.concat_map (fun (k, f) -> keyed (p @ [ k ]) f) (fields_of a) in
    List.concat_map (fun a -> (p, a) :: under a) (List.filter (( <> ) plain) (atoms id))
  in
  (* The same of [id], what the state's [x] holds, at each key its type has, with
     what the functions there hold. *)
  let keys_of = Hashtbl.create 8 in
  let parts x id =
    if not (Hashtbl.mem keys_of x) then Hashtbl.add keys_of x (keys x);
    List.iter (fun p -> ignore (path id p)) (Hashtbl.find keys_of x);
    let held a = List.concat_map reach ((get a).held @ (get a).reads) in
    List.concat_map (fun (p, a) -> List.map (fun x -> (p, x)) (a :: held a)) (keyed [] id)
  in
  (* For each name of the state among [named], with what each holds: the keys
     to what it shares with another, or that is held elsewhere, and why. *)
  let share named =
    let family = all (fun a -> (get a).members @ Option.to_list (get a).base) in
    let found = List.map (fun (x, shown, v) -> (x, shown, parts x v)) named in
    let at = Hashtbl.create 16 in
    List.iter
      (fun (x, shown, ps) ->
        List.iter
          (fun (p, a) -> List.iter (fun f -> Hashtbl.add at f (x, shown, p)) (family a))
          ps)
      found;
    let other x p (y, shown, q) =
      let twice = if y = x then " twice" else "" in
      if (y, q) = (x, p) then None
      else Some (x, p, Printf.sprintf "the file's `%s` holds it%s" shown twice)
    in
    List.concat_map
      (fun (x, _, ps) ->
        if state x = None then []
        else
          List.concat_map
            (fun (p, a) ->
              match (get a).outer with
              | Some why -> [ (x, p, why) ]
              | None ->
                  List.concat_map
                    (fun f -> List.filter_map (other x p) (Hashtbl.find_all at f))
                    (family a))
            ps)
      found
  in
  (* The parts of the state's values that a call writes, each with its name and
     keys: those of [names], and with a function that isn't known, any. *)
  let parts_written (names, calls) =
    let named (x, p) = List.map (fun a -> (x, p, a)) (atoms (path (holds_of x) p)) in
    let any (x, (_, v)) = List.map (fun (p, a) -> (x, p, a)) (parts x v) in
    List.concat_map named names @ if calls = Never then [] else List.concat_map any !memos
  in
  (* [id] once written at [paths], the keys to each part: what a name of the
     [state] holds is still a part of it. *)
  let rec version ?inside ?state id paths =
    let keys =
      List.sort_uniq compare
        (List.filter_map (function k :: _ -> Some k | [] -> None) paths)
    in
    let under k =
      List.filter_map (function k' :: p when k' = k -> Some p | _ -> None) paths
    in
    let fields =
      if inside <> None then []
      else List.map (fun k -> (k, version ?state (field id k) (under k))) keys
    in
    make ~base:id ?state ~fields ?inside ()
  in
  (* Each name of the state holds what it did, but written at [parts]. *)
  let rewrite_state parts =
    let after (x, (shown, v)) =
      match List.filter_map (fun (y, p) -> if x = y then Some p else None) parts with
      | [] -> (x, (shown, v))
      | paths -> (x, (shown, version ~state:true v paths))
    in
    memos := List.map after !memos
  in
  (* Each name of the state holds what a task may have given of it. *)
  let hold_lent () =
    let one (x, keys, part) =
      let rec under id = function
        | [] -> union [ id; part ]
        | k :: keys ->
            let f = under (field id k) keys in
            let put a = (get a).fields <- (k, f) :: List.remove_assoc k (get a).fields in
            List.iter put (atoms id);
            id
      in
      let v = under (holds_of x) keys in
      memos := (x, (Value.unqualified x, v)) :: List.remove_assoc x !memos
    in
    List.iter one !lent
  in
  (* What the names hold, held by what each shares it with. *)
  let hold_shared () =
    let shares (x, (_, v)) = List.iter (fun (p, why) -> hold why (path v p)) (shared x) in
    List.iter shares !memos
  in
  (* Where other code may read or change the file's state: at the end of the
     form's own code, at an @, and where a call may change it. Each name's
     value is seen there. A call that [writes] parts of it waits to, but for
     those held elsewhere, which what it shares says, so that the call copies
     them itself; when all it writes is known, the names hold what they did, once
     written. After any other code, each value is held by the name, as that code
     finds it. [holders] are other names of the file, with what they hold. *)
  let checkpoint ?(holders = []) ?writes st (span : Reader.span) why =
    let named = List.map (fun (x, (shown, v)) -> (x, shown, v)) !memos in
    shares := share (named @ holders) @ !shares;
    let st =
      List.fold_left (fun st (_, x, v) -> see_all ~why:(lazy (why x)) st span v) st named
    in
    let st =
      List.fold_left
        (fun st (x, p, a) ->
          if (get a).outer <> None then st
          else
            let w = State (key x, p) and steps = List.map (( ^ ) ":") p in
            wait st (span, w, Value.unqualified x, steps) a)
        st
        (Option.fold writes ~none:[] ~some:parts_written)
    in
    (match writes with
    | Some (parts, Never) ->
        rewrite_state parts;
        hold_shared ()
    | _ ->
        List.iter (fun (_, (x, v)) -> hold (holds_now x) v) !memos;
        memos := []);
    st
  in
  let may_change (at : Reader.span) x =
    Printf.sprintf "the file's `%s` holds it, and line %d may change it" x (line at.start)
  in
  (* What a call that [acts] of a function doing [s] with [args] writes of the
     state: what the function does, and, when it calls what it is given, what
     each of those does. *)
  let changes acts s args types =
    let given = if s.calls = When_given then args else [] in
    let known = List.filter_map (Hashtbl.find_opt fns) given in
    let unseen i v =
      let ty = Option.join (List.nth_opt types i) in
      v <> plain
      && (not (Hashtbl.mem fns v))
      && Option.fold ty ~none:true ~some:Types.holds_fn
    in
    let calls = if s.calls = When_given then Never else s.calls in
    let calls = List.fold_left (fun c g -> max c g.calls) calls known in
    let any = List.exists Fun.id (List.mapi unseen given) in
    ( List.concat_map (fun s -> names_in s.writes) (s :: known),
      min acts (if any then Always else calls) )
  in
  (* [id], and all it holds, but what a function there reads by the state's names. *)
  let found =
    all (fun a -> (get a).members @ (get a).held @ List.map snd (fields_of a))
  in
  (* A call at [e] of a function [f] doing [s] with [args], named [names] in the
     list: it reads all it is given, then writes and gives back as [s] says. A
     part it writes that it is also given another way copies, since the call
     reads that meanwhile, and so does one it reads late, once the call may have
     changed the state it is a part of. *)
  let apply ?(types = []) (e : expr) st s f args names =
    let w = e.span and acts = !(e.acts) in
    let st = see_all st w f in
    let st =
      List.fold_left2
        (fun st a n -> see_all ~why:(lazy (still (render n))) st w a)
        st args names
    in
    let changed = changes acts s args types and copied = ref [] in
    let waits = match typed e with Some (Con ("Task", _)) -> true | _ -> false in
    let late_in = Printf.sprintf "the call reads it after the file's `%s` may change" in
    let reads_late (p, all) parts a =
      let known = List.filter_map Fun.id parts in
      let known, calls =
        if List.mem None parts then
          (known @ fst changed, if waits then Always else snd changed)
        else (known, Never)
      in
      (* First, as it finds the parts that those of the argument are looked up in. *)
      let written = parts_written (known, calls) in
      let reads x =
        List.iter
          (fun (j, p) ->
            let named = List.map Option.some known in
            let any = if calls = Never then [] else [ None ] in
            late := List.map (fun x -> ((j, p, all), x)) (named @ any) @ !late)
          (params_in (origins_of x));
        List.iter
          (fun (y, q, b) ->
            if x = b && x <> plain && (get x).outer = None then (
              let shown = Value.unqualified y in
              copied := (y, q) :: !copied;
              copy ~of_:x
                (w, State (key y, q), shown, List.map (( ^ ) ":") q)
                (late_in shown)))
          written
      in
      List.iter reads (if all then found (path a p) else atoms (path a p))
    in
    List.iter
      (fun ((i, p, all) as read) ->
        let parts = List.filter_map (fun (r, x) -> if r = read then Some x else None) in
        Option.iter (reads_late (p, all) (parts s.late)) (List.nth_opt args i))
      (List.sort_uniq compare (List.map fst s.late));
    if acts <> Never then List.iter (reads_late ([], true) [ None ]) (get f).held;
    (* A copy of the state reads it, so a write waiting on it copies too. *)
    let read st (x, _) =
      see_all ~why:(lazy (may_change w (Value.unqualified x))) st w (holds_of x)
    in
    let st = List.fold_left read st !copied in
    rewrite_state !copied;
    let given = List.mapi (fun i a -> (i, a)) args and writes = params_in s.writes in
    let others i =
      List.concat_map (fun (j, a) -> if j = i then [] else reach a) ((-1, f) :: given)
    in
    let st =
      List.fold_left
        (fun st (i, p) ->
          match List.assoc_opt i given with
          | None -> st
          | Some a ->
              let part = typed_path (Option.join (List.nth_opt types i)) a p
              and twice = Printf.sprintf "line %d gives it twice" (line w.start) in
              let root, steps = List.nth names i in
              let w = (w, Arg (i, p), root, steps @ List.map (( ^ ) ":") p) in
              if part = plain then st
              else if List.exists (fun x -> List.mem x (others i)) (atoms part) then (
                copy ~of_:part w twice;
                st)
              else wait st w part)
        st writes
    in
    let after =
      List.map
        (fun (i, a) ->
          match List.filter_map (fun (j, p) -> if i = j then Some p else None) writes with
          | [] -> a
          | ps -> version ?inside:s.result.inside a ps)
        given
    in
    (* What it keeps is held as the call leaves it. *)
    List.iter
      (fun i ->
        Option.iter (hold "what the call gives back holds it") (List.nth_opt after i))
      s.keeps;
    let st =
      if acts = Never then st
      else (
        if not !own then inside_changes := true;
        calls := max !calls (snd changed);
        if snd changed <> Never then wrote !now None;
        checkpoint ~writes:changed st w (may_change w))
    in
    let before = List.map (fun (x, _) -> (x, holds_of x)) s.sets in
    let part_of arg (from, p) =
      let whole =
        match from with
        | (Name x | After x) when waits ->
            let v = make ~origins:[ Some (Name x, []) ] () in
            lent := (x, p, path v p) :: !lent;
            Some v
        | Param i -> arg i
        | Name x when List.mem_assoc x before -> List.assoc_opt x before
        | Name x | After x -> Some (holds_of x)
        | Captured v -> Some (here v)
      in
      Option.map (fun a -> path a p) whole
    in
    (* What is at the keys of a value the function leaves is put in the values the
       call made or wrote, never in what it was given. *)
    let mine =
      List.filteri (fun i _ -> List.mem_assoc (Param i) s.writes) after
      @ List.map (fun (x, _) -> holds_of x) (names_in s.writes)
    in
    let leaves arg l =
      let gives = List.filter_map (part_of arg) l.gives in
      let outer = Option.to_list (Option.map (fun why -> make ~outer:why ()) l.outer) in
      let made =
        if l.made || gives @ outer = [] then [ make ?inside:l.inside () ] else []
      in
      let mine = List.concat_map atoms (made @ mine) in
      let fresh =
        List.filter (fun a -> List.mem a mine) (List.concat_map atoms (gives @ made))
      in
      let value = function
        | Of part -> part_of arg part
        | Made -> Some (make ())
        | Elsewhere why -> Some (make ~outer:why ())
      in
      let rec put a p v =
        match p with
        | [] -> ()
        | [ k ] -> (get a).fields <- (k, v) :: List.remove_assoc k (get a).fields
        | k :: (k' :: _ as p) ->
            let c = version (field a k) [ [ k' ] ] in
            (get a).fields <- (k, c) :: List.remove_assoc k (get a).fields;
            List.iter (fun c -> put c p v) (atoms c)
      in
      List.iter
        (fun p ->
          let at =
            List.filter_map (fun (p', x) -> if p' = p then value x else None) l.parts
          in
          List.iter (fun a -> put a p (union at)) fresh)
        (List.sort_uniq compare (List.map fst l.parts));
      union (gives @ made @ outer)
    in
    (* The names it sets, or with [maybe], those it may have set by now. *)
    let set ?(maybe = false) arg sets =
      let left (x, l) =
        let v = leaves arg l in
        (x, (Value.unqualified x, if maybe then union [ holds_of x; v ] else v))
      in
      let sets = List.map left sets in
      memos := sets @ List.filter (fun (x, _) -> not (List.mem_assoc x sets)) !memos
    in
    let arg = List.nth_opt after in
    set ~maybe:waits arg s.sets;
    (* A function given may run any number of times, on what isn't known here. *)
    let unseen _ = Some (make ~outer:"what the call was given holds it" ()) in
    if s.calls = When_given then
      List.iter
        (fun g -> List.iter (fun _ -> set ~maybe:true unseen g.sets) g.sets)
        (List.filter_map (Hashtbl.find_opt fns) args);
    if acts <> Never then hold_shared ();
    (st, leaves arg s.result)
  in
  let either a b = Ids.union (fun _ x y -> Some (List.sort_uniq compare (x @ y))) a b in
  let rec pattern v (p : pattern) =
    match p.pat with
    | PVar x -> [ (x, Val v) ]
    | PCtor (_, ps) ->
        List.concat_map (pattern (make ~outer:"a constructor holds it" ())) ps
    | PVector ps -> List.concat_map (pattern (make ~outer:"a vector holds it" ())) ps
    | _ -> []
  in
  (* Each of [xs] by [f], as the branches of an if or a match: each runs as if
     the others didn't, and what one holds is held after them, as what each
     name of the state holds after one is after them. *)
  let branches f xs =
    incr branched;
    let id = !branched and was = !now in
    let start = !holds and known = !memos in
    let rec since l =
      if l == start then [] else match l with h :: l -> h :: since l | [] -> []
    in
    let ends =
      List.mapi
        (fun i x ->
          now := (id, i) :: was;
          memos := known;
          let st, v = f x in
          let left = !memos in
          now := was;
          let held = List.map (fun (a, was) -> (a, was, (get a).outer)) (since !holds) in
          List.iter (fun (a, was, _) -> (get a).outer <- was) held;
          holds := start;
          ((st, make ~members:[ v ] ~branch:(id, i) ()), held, left))
        xs
    in
    let names = List.concat_map (fun (_, _, left) -> left) ends in
    memos :=
      List.map
        (fun (x, (shown, _)) ->
          let before = lazy (first x) in
          let after i (_, _, left) =
            let v =
              match List.assoc_opt x left with
              | Some (_, v) -> v
              | None -> Lazy.force before
            in
            make ~members:[ v ] ~branch:(id, i) ()
          in
          (x, (shown, union (List.mapi after ends))))
        (List.sort_uniq (fun (x, _) (y, _) -> compare x y) names);
    List.iter
      (fun (_, held, _) ->
        List.iter
          (fun (a, was, now) ->
            if (get a).outer = None then (
              holds := (a, was) :: !holds;
              (get a).outer <- now))
          held)
      ends;
    List.map (fun (e, _, _) -> e) ends
  in
  (* [e] in [scope]: the writes waiting after it, and its value. What a body
     ends with is given back, so it is seen where it is reached, in its own
     branch. *)
  let rec walk ?(tail = false) scope st (e : expr) =
    let st, v = step ~tail scope st e in
    let v = if scalar (typed e) then plain else v in
    promise (typed e) v;
    match e.kind with
    | If _ | Match _ | Let _ | Par_let _ -> (st, v)
    | Call { func = { kind = Var "task/and-then"; _ }; _ } when e.origin = Some "@" ->
        (st, v)
    | _ when tail -> (see_all st e.span v, v)
    | _ -> (st, v)
  and step ~tail scope st (e : expr) =
    (match e.kind with Set _ | Update _ | Call _ -> tell e | _ -> ());
    match e.kind with
    | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ | Quote _ | Pass -> (st, plain)
    | Var x -> (st, name scope x e)
    | Vector items ->
        let st, vs = walk_all scope st items in
        let st = see_each st items vs in
        List.iter (hold "a vector holds it") vs;
        (st, make ())
    | Record fs ->
        let st, vs = walk_all scope st (List.map snd fs) in
        (st, make ~fields:(List.combine (List.map fst fs) vs) ())
    | Get { key; record } -> read scope st e record [ Key (key, e.span) ]
    | Read { target; path } -> read scope st e target path
    | Set { target; path; value } ->
        let st, t = walk scope st target in
        let was = !memos in
        let st = indices scope st path in
        let st, v = walk scope st value in
        (* A build may read what it writes again, once the value is found. *)
        let changed x = List.assoc_opt x was <> List.assoc_opt x !memos in
        let rec again (e : expr) =
          match e.kind with
          | Var x when not (List.mem_assoc x scope) && changed x ->
              hold (holds_now (text e.span)) t
          | Get { record = e; _ } | Read { target = e; _ } -> again e
          | _ -> ()
        in
        again target;
        along st e (short (text target.span), []) (typed e) path (fun st _ _ -> (st, v)) t
    | Update { target; path; func } ->
        let st, t = walk scope st target in
        let st = indices scope st path in
        let st, f = walk scope st func in
        let s = Option.fold (Hashtbl.find_opt fns f) ~none:(unknown 1) ~some:stored in
        along st e
          (short (text target.span), [])
          (typed e) path
          (fun st old what ->
            apply e st s f [ old ] [ what ])
          t
    | Change { target; value } ->
        let st, v = walk scope st value in
        let x = match target.kind with Var x -> x | _ -> assert false in
        memos := (x, (text target.span, v)) :: List.remove_assoc x !memos;
        if not !own then inside_changes := true;
        (st, plain)
    | Send x ->
        let st, v = walk scope st x in
        (see_all st x.span v, plain)
    | Fn l -> closure scope st e l
    | Let { bindings; body; how } ->
        let scope, st =
          List.fold_left
            (fun (scope, st) ((b : binding), (v : expr)) ->
              match v.kind with
              | Fn l ->
                  let self = if how = Recursive then Some b.name else None in
                  let st, c = closure ?self scope st v l in
                  ((b.name, Local (Hashtbl.find fns c, c)) :: scope, st)
              | _ ->
                  let st, x = walk scope st v in
                  ((b.name, Val x) :: scope, st))
            (scope, st) bindings
        in
        walk ~tail scope st body
    (* Its bindings are worked out one after the other, not as running
       together. *)
    | Par_let { bindings; body } ->
        walk ~tail scope st { e with kind = Let { bindings; body; how = Names } }
    | If { condition; then_branch; else_branch } -> (
        let st, c = walk scope st condition in
        let st = see st e.span c in
        let bs = [ then_branch; else_branch ] in
        let go b = walk ~tail scope (if passes e then st else let_go scope bs b st) b in
        match branches go bs with
        | [ (st1, a); (st2, b) ] -> (either st1 st2, union [ a; b ])
        | _ -> assert false)
    | Match { scrutinee; clauses } ->
        let st, v = walk scope st scrutinee in
        let st = see st scrutinee.span v in
        let go (p, b) =
          let st = if passes b then st else let_go scope (List.map snd clauses) b st in
          walk ~tail (pattern v p @ scope) st b
        in
        let ends = branches go clauses in
        (List.fold_left either Ids.empty (List.map fst ends), union (List.map snd ends))
    | Call _ when delayed e <> None -> walk ~tail scope st (Option.get (delayed e))
    | Call _ when held e <> None ->
        let x, name, body = Option.get (held e) in
        let rec wait (e : expr) =
          match (held e, e.kind) with
          | Some (_, _, rest), _ -> wait rest
          | None, Call { args = task :: _; _ } -> task.span
          | _ -> e.span
        in
        early := (x.span, wait body) :: !early;
        walk ~tail scope st
          { e with kind = Let { bindings = [ (name, x) ]; body; how = Names } }
    (* The code after an @ runs once in each run of the task. *)
    | Call
        {
          func = { kind = Var "task/and-then"; _ };
          args = [ task; { kind = Fn l; origin = Some "@"; _ } ];
        }
      when e.origin = Some "@" ->
        let st, t = walk scope st task in
        let waits x =
          Printf.sprintf "the file's `%s` holds it while line %d waits" x
            (line task.span.start)
        in
        let st = checkpoint ~writes:([], Always) st e.span waits in
        wrote !now None;
        hold_lent ();
        walk ~tail
          (List.map (fun (p : binding) -> (p.name, Val t)) l.params @ scope)
          st l.body
    | Call { func = { kind = Var c; _ }; args } when Analyze.is_upper c ->
        let st, vs = walk_all scope st args in
        let st = see_each st args vs in
        List.iter (hold "a constructor holds it") vs;
        (st, make ~inside:"a constructor holds it" ())
    | Call { func; args } ->
        let once =
          Option.bind !running (fun (x : expr) ->
              match x.kind with
              (* A request runs as what decodes its answer does. *)
              | Call { func = { kind = Var "vastra.http/decoded*"; _ }; args = [ asked ] }
                when asked == e ->
                  Some x
              | _ -> if x == e then Some x else None)
        in
        let st, f = walk scope st func in
        let st, vs = walk_all scope st args in
        let names = List.map (fun (a : expr) -> (short (text a.span), [])) args in
        let known v = Option.map stored (Hashtbl.find_opt fns v) in
        let local = match func.kind with Var x -> List.assoc_opt x scope | _ -> None in
        let native =
          match (func.kind, local) with
          | Var x, None -> ( match global x with Typed ty -> Some ty | _ -> None)
          | _ -> None
        in
        let s =
          match (local, native) with
          | Some (Local (s, _)), _ -> s
          | _, Some ty ->
              let s, spread = by_type (text func.span) ty (List.map known vs) in
              List.iter
                (fun j ->
                  copy
                    (e.span, Each j, "each element of " ^ fst (List.nth names j), [])
                    "a vector holds them")
                spread;
              s
          | _ -> Option.value (Hashtbl.find_opt fns f) ~default:(unknown (List.length vs))
        in
        (* A function of the program's, given a function that keeps or gives back
           what is held elsewhere, may too, with what it is given. *)
        let unseen g =
          g.result.outer <> None || g.result.inside <> None || kept_by g <> []
        in
        let s =
          if
            native = None
            && List.exists (fun v -> Option.fold (known v) ~none:false ~some:unseen) vs
          then
            let outer = Some "what a function given to the call gives back holds it" in
            {
              s with
              result = { s.result with outer };
              keeps = List.mapi (fun i _ -> i) vs;
            }
          else s
        in
        (* buffer takes what it's given as a write does, and that copy, if
           there is one, is asked for. *)
        let s =
          match (func.kind, native) with
          | Var "buffer", Some _ ->
              Hashtbl.replace asked e.span ();
              let all = [ (Param 0, []) ] in
              { nothing with writes = all; result = { empty with gives = all } }
          | _ -> s
        in
        let s =
          if s.later = [] then s
          else if once <> None then (
            let mark x =
              let told = Option.value !(x.copies) ~default:[] in
              if reruns s <> [] && not (List.mem Once told) then
                x.copies := Some (Once :: told)
            in
            Option.iter mark once;
            s)
          else (
            List.iter
              (fun (i, p, all) ->
                let root, steps = List.nth names i and a = List.nth vs i in
                let part = typed_path (typed (List.nth args i)) a p in
                let where = Rerun { name = root; keys = p; all } in
                let what = (e.span, where, root, steps @ List.map (( ^ ) ":") p) in
                if part <> plain then
                  copy ~of_:part what "a task that can run again holds it")
              (reruns s);
            stored s)
        in
        let st = see_all st func.span f in
        apply ~types:(List.map typed args) e st s f vs names
    | Quasi q ->
        let hole st x =
          let st, v = walk scope st x in
          see_all st x.span v
        in
        let rec template st = function
          | Unquote x -> hole st x
          | Coll (_, items) ->
              List.fold_left
                (fun st -> function Item q -> template st q | Splice x -> hole st x)
                st items
          | Leaf _ -> st
        in
        (template st q, make ())
    | Task_of x ->
        running := Some x;
        walk scope st x
    | Await x | Run x | Copy { value = x; _ } -> walk scope st x
    | Platform _ -> assert false (* the checker chose *)
  and walk_all scope st es =
    let st, vs =
      List.fold_left
        (fun (st, vs) e ->
          let st, v = walk scope st e in
          (st, v :: vs))
        (st, []) es
    in
    (st, List.rev vs)
  and indices scope st path =
    List.fold_left
      (fun st -> function At i -> fst (walk scope st i) | Key _ -> st)
      st path
  and name scope x (e : expr) =
    match List.assoc_opt x scope with
    | Some (Val v) -> here v
    | Some (Local (_, c)) -> c
    | None -> (
        match global x with
        | Held when Analyze.is_upper x -> (
            match typed e with
            | Some (Fun (ps, _, _)) ->
                let c = make () and keeps = List.mapi (fun i _ -> i) ps in
                let inside = Some "a constructor holds it" in
                let result = { empty with made = true; inside } in
                Hashtbl.replace fns c { nothing with result; keeps };
                c
            | _ -> plain)
        | Held when state x <> None ->
            if not !own then inside_reads := (x, text e.span) :: !inside_reads;
            memo x (text e.span)
        | Held -> make ~outer:(holds_now (text e.span)) ()
        | Worked s ->
            let c = make () in
            Hashtbl.replace fns c s;
            c
        | Typed ty ->
            let c = make () in
            Hashtbl.replace fns c (fst (by_type x ty []));
            c)
  (* (get target path): each map on the way is seen, and what is read; past an
     index, what is read is held by its vector. *)
  and read scope st (e : expr) target path =
    let st, t = walk scope st target in
    let st, v, _ =
      List.fold_left
        (fun (st, v, ty) step ->
          match step with
          | Key (k, _) ->
              let ty = Option.bind ty (fun t -> at_key t k) in
              let f = field v k in
              promise ty f;
              (see ~key:k st e.span v, f, ty)
          | At i ->
              let st = see st e.span v in
              let st, _ = walk scope st i in
              (st, make ~outer:"a vector holds it" (), element ty))
        (st, t, typed target)
        path
    in
    (see st e.span v, v)
  (* Writing [id] at [w] along [steps], the last given what [last] makes of the
     old value there. Each level is written; past an index, the element is held
     by its vector, and copies. *)
  and along st (w : expr) what ty steps last id =
    let st = see ~why:(lazy (still (render what))) st w.span id in
    let keys = match steps with Key (k, _) :: _ -> Some [ k ] | _ -> None in
    let st =
      let level = Level (List.length (snd what)) in
      wait ?keys st (w.span, level, fst what, snd what) id
    in
    match steps with
    | Key (k, _) :: rest ->
        let what = (fst what, snd what @ [ ":" ^ k ]) and old = field id k in
        let ty = Option.bind ty (fun t -> at_key t k) in
        promise ty old;
        let st, child =
          if rest = [] then last st old what else along st w what ty rest last old
        in
        (st, make ~base:id ~fields:[ (k, child) ] ())
    | At i :: rest ->
        let held = "a vector holds it" in
        let what = (fst what, snd what @ [ short (text i.span) ]) in
        let old = make ~outer:held () in
        let st =
          if rest = [] then (
            let st, v = last st old what in
            let st = see_all ~why:(lazy (still (render what))) st w.span v in
            hold held v;
            st)
          else fst (along st w what (element ty) rest last old)
        in
        (st, version id [ [] ])
    | [] -> last st id what
  (* The function [l] made at [e]: what it does, and the value it is, holding
     what it reads from outside, which is seen now and at each call. What a
     function made inside it reads from outside this one, it reads too. *)
  and closure ?self scope st (e : expr) (l : lambda) =
    tell e;
    (* A handler's body is the form's own code. *)
    let s, holds, keeps = lambda ?self ~mine:(e.origin = Some "on") scope l in
    List.iter (fun v -> ignore (here v)) holds;
    List.iter (fun v -> hold "a function keeps it" (here v)) keeps;
    let reads, changes = if !own then (!inside_reads, !inside_changes) else ([], false) in
    if !own then (
      inside_reads := [];
      inside_changes := false);
    let found () = List.map (fun (x, shown) -> memo x shown) reads in
    let writes = (names_in s.writes, s.calls) in
    let st = List.fold_left (fun st v -> see_all st e.span v) st (holds @ found ()) in
    let st =
      if changes then checkpoint ~writes st e.span (may_change e.span) else st
    in
    let c = make ~held:holds ~reads:(found ()) () in
    Hashtbl.replace fns c s;
    (st, c)
  (* What the body of [l] does with its parameters, and what it reads from
     outside. The body runs at each call: no write waits at its start. One
     that calls itself is worked out again, taking its calls to do what the
     last try found, until that holds. *)
  and lambda ?self ?(mine = false) scope (l : lambda) =
    let try_with assumed =
      let was = (!copies, !waited, !kept, !captured) and was_now = !now in
      let was_state = (!written, !calls, !late, !lent) in
      let was_own = !own and was_memos = !memos and was_begun = !begun in
      own := mine;
      begun := Dynarray.length heap;
      memos := [];
      now := [];
      copies := Hashtbl.create 8;
      waited := [];
      kept := [];
      captured := [];
      written := [];
      calls := Never;
      late := [];
      lent := [];
      let params =
        List.mapi
          (fun i (p : binding) ->
            let v = make ~origins:[ Some (Param i, []) ] () in
            if written_buffer p then mark v;
            (p.name, Val v))
          l.params
      in
      let me = Option.to_list (Option.map (fun n -> (n, Local (assumed, plain))) self) in
      let st, r = walk ~tail:true (params @ me @ scope) Ids.empty l.body in
      ignore (checkpoint ~writes:([], Never) st l.body.span holds_now);
      (* A buffer it is given and gives back or keeps, its callers give it as
         buffer would: a copy where they still hold it. *)
      let s =
        let s = summarise r in
        let held i = List.mem i (kept_or_given s) in
        let promised =
          List.concat
            (List.mapi
               (fun i p -> if written_buffer p && held i then [ (Param i, []) ] else [])
               l.params)
        in
        let s = { s with writes = both promised s.writes } in
        if delayed l.body = None then s
        else
          let s = { s with later = List.mapi (fun i _ -> i) l.params } in
          let rerun (i, keys, all) =
            Rerun { name = (List.nth l.params i).name; keys; all }
          in
          l.body.copies := Some (List.map rerun (reruns s));
          s
      in
      let keeps = List.filter_map (function Captured v -> Some v | _ -> None) !kept in
      let found = (!copies, List.map fst !captured, keeps) in
      let c, w, k, cap = was in
      copies := c;
      waited := w;
      kept := k;
      captured := cap;
      (let w, c, l, given = was_state in
       written := w;
       calls := c;
       late := l;
       lent := given);
      now := was_now;
      own := was_own;
      memos := was_memos;
      begun := was_begun;
      (s, found)
    in
    let rec settle assumed n =
      let s, found = try_with assumed in
      let s = join assumed s in
      if self = None || s = assumed || n = 0 then (s, found) else settle s (n - 1)
    in
    let s, (mine, holds, keeps) = settle nothing 10 in
    Hashtbl.iter copy mine;
    (s, holds, keeps)
  (* What a function's body, that gives [r], leaves its callers, with what it wrote
     and kept. What keys don't lead to, as what a function made inside reads from
     outside, is foreign: the parameters there are kept, and the keys of what it
     leaves may hold what is held elsewhere. *)
  and summarise r =
    let copied w = Hashtbl.mem !copies w in
    let writes =
      List.concat_map (fun (a, w) -> if copied w then [] else origins_of a) !waited
    in
    (* A copy is no part of what it copies. *)
    let origins a =
      let from = Option.fold (get a).base ~none:[] ~some:atoms in
      if List.exists (fun (a, w) -> List.mem a from && copied w) !waited then [ None ]
      else (get a).origins
    in
    let keeps = ref (List.filter_map (function Param i -> Some i | _ -> None) !kept) in
    (* What [r] is, a part of what is in [places] being that. *)
    let left places r =
      let parts = ref [] and inside = ref None in
      let foreign id =
        List.iter
          (fun a ->
            List.iter
              (fun (i, _) ->
                keeps := i :: !keeps;
                if !inside = None then inside := Some "what the call was given holds it")
              (params_in (List.filter_map Fun.id (origins a)));
            if !inside = None then inside := (get a).outer)
          (reach id)
      in
      let found a =
        let one o =
          match ((get a).outer, o) with
          | _, Some (((Name _ | Captured _), _) as o) | None, Some o -> Of o
          | Some why, _ -> Elsewhere why
          | None, None ->
              Option.fold (List.assoc_opt a places) ~none:Made ~some:(fun o -> Of o)
        in
        sorted (List.map one (origins a))
      in
      (* The keys [at] of what it leaves hold [a]. *)
      let rec part at a = if a <> plain then List.iter (is at a) (found a)
      and is at a x =
        parts := (at, x) :: !parts;
        match x with
        | Of (After _, _) | Elsewhere _ -> ()
        | Of o -> keys at o a
        | Made ->
            let key (k, f) = List.iter (part (at @ [ k ])) (atoms f) in
            List.iter key (fields_of a);
            List.iter foreign ((get a).held @ (get a).reads)
      (* What the keys of [a] hold, but for what is there in [x], whose part [p]
         [a] is. *)
      and keys at (x, p) a =
        List.iter
          (fun (k, f) ->
            let at = at @ [ k ] and o = (x, p @ [ k ]) in
            List.iter
              (fun b -> if origins b = [ Some o ] then keys at o b else part at b)
              (atoms f))
          (fields_of a)
      in
      List.iter (part []) (atoms r);
      let whole, parts = List.partition (fun (at, _) -> at = []) (sorted !parts) in
      let whole = List.map snd whole in
      {
        gives = List.filter_map (function Of o -> Some o | _ -> None) whole;
        made = List.mem Made whole;
        outer = List.find_map (function Elsewhere why -> Some why | _ -> None) whole;
        parts;
        inside = !inside;
      }
    in
    let set (x, (_, v)) =
      let l = left [] v in
      if l = { empty with gives = [ (Name x, []) ] } then None else Some (x, l)
    in
    let place (x, (_, v)) = List.map (fun (p, a) -> (a, (After x, p))) (keyed [] v) in
    let sets = List.sort compare (List.filter_map set !memos) in
    let result = left (List.concat_map place !memos) r in
    {
      writes = sorted writes;
      calls = !calls;
      late = sorted !late;
      result;
      sets;
      keeps = sorted !keeps;
      later = [];
    }
  in
  let worked =
    match t with
    | Def { name = { name; _ }; value = { kind = Fn l; _ } as e; _ } ->
        let self = if List.mem name (Ast.references e) then Some name else None in
        let s, _, _ = lambda ?self ~mine:true [] l in
        Some (name, s)
    | Def { name; value = e; _ } ->
        own := true;
        let st, v = walk ~tail:true [] Ids.empty e in
        let holders = [ (name.name, text name.name_span, v) ] in
        ignore (checkpoint ~holders st e.span holds_now);
        None
    | Expr e | On { handler = e; _ } ->
        own := true;
        ignore (checkpoint (fst (walk ~tail:true [] Ids.empty e)) e.span holds_now);
        None
    | View { place; draw; _ } ->
        own := true;
        let st, _ = walk [] Ids.empty place in
        ignore (checkpoint (fst (walk ~tail:true [] st draw)) draw.span holds_now);
        None
    (* A macro's code runs as it expands other code. *)
    | Macro { params; rest; body; _ } ->
        ignore (lambda [] { params = params @ Option.to_list rest; gives = None; body });
        None
    | Type _ | Native _ | Ns _ -> None
  in
  (* A branch lets go each vector that every working out of it let go. *)
  List.iter
    (fun ((b : expr), x, w) ->
      match !(b.copies) with
      | Some cs when not (Hashtbl.mem spoilt w || List.mem (Gone x) cs) ->
          b.copies := Some (Gone x :: cs)
      | _ -> ())
    !probed;
  let rows =
    Hashtbl.fold
      (fun (at, _, root, steps) why rows -> (at, root, steps, why) :: rows)
      !copies []
  in
  (* Of the parts one write copies, the outermost: its copy holds the rest. *)
  let rec prefix a b =
    match (a, b) with [], _ -> true | x :: a, y :: b -> x = y && prefix a b | _ -> false
  in
  let outermost (at, root, steps, _) =
    not
      (List.exists
         (fun (at', root', steps', _) ->
           at = at' && root = root' && steps' <> steps && prefix steps' steps)
         rows)
  in
  let say (at, root, steps, why) =
    {
      at;
      says =
        Printf.sprintf "%s copies %s: %s" (short (text at)) (render (root, steps)) why;
    }
  in
  let refusal ((at : Reader.span), _, _, _) why l =
    let with_it ((read : Reader.span), wait) =
      wait = at || (at.start <= read.start && read.stop <= at.stop)
    in
    let first = List.find_opt with_it !early in
    (at, why, Option.map (fun (read, _) -> short (text read)) first) :: l
  in
  let refused = Hashtbl.fold refusal refused [] in
  ( List.map say (List.filter outermost rows),
    worked,
    List.sort_uniq compare !shares,
    List.sort compare refused )
