(* Used once: a name holding a buffer is used once on each path through
   the code, so set and update can change the buffer in place and no one sees
   the old value. Reads may come before that use: a read finishes before
   anything changes, and so does lending part of a map to a function that only
   reads it. A function made inside may read a buffer from outside: it is a
   read for as long as it can be called, so it is called or given to a call,
   never kept. A function's type says which parameters it only reads. Checked
   after inference, on the types it found. *)

open Ast
module Ids = Map.Make (Int)

(* Whether a value of a type holds a buffer: never, maybe (a generic type, or
   (vector a), a vector or a buffer), or surely. *)
type held = Never | Generic | Either | Surely

(* What a function does with what it is given: the parameters it only reads,
   and [lends], those written as functions that only read some of theirs,
   (-> &G Int G), with those. *)
type fn = { reads : int list; lends : (int * int list) list }

let takes = { reads = []; lends = [] }

(* What inference found. [line]: the line of a byte of the source. *)
type found = {
  binding : binding -> Types.t; (* a parameter's or a let's *)
  pattern : pattern -> Types.t; (* a pattern variable's *)
  got : expr -> Types.t; (* what a get gives, what a vector holds *)
  gives_fn : expr -> bool; (* a call's value may hold a function: a function or a task *)
  hold_task : expr -> unit; (* the task a call makes holds a buffer *)
  same_kind : Types.t -> expr -> unit; (* ... if a task of this type does *)
  task_of : Types.t -> Types.t option; (* what a task gives *)
  state : string -> Types.t option; (* a name of the file's state, which set! changes *)
  held : Types.t -> held;
  no_buffer : Types.t -> string -> unit; (* a type holds no buffer, and why *)
  fn : string -> fn; (* a global function's *)
  shown : string -> string; (* a global name as typed here *)
  line : int -> int;
}

(* A written function type's parts without the & before a parameter it only
   reads, and those parameters. *)
let rec strip i = function
  | ({ Reader.form = Symbol "&"; _ } : Reader.node) :: p :: rest ->
      let ps, rs = strip (i + 1) rest in
      (p :: ps, i :: rs)
  | p :: rest ->
      let ps, rs = strip (i + 1) rest in
      (p :: ps, rs)
  | [] -> ([], [])

(* The parameters a written function type marks &. *)
let marks : Reader.node option -> int list = function
  | Some { form = List ({ form = Symbol ("->" | "->!" | "->?"); _ } :: parts); _ } ->
      snd (strip 0 parts)
  | _ -> []

(* What uses a name from outside it: a function, or a par/let binding, which
   runs with the others. Each makes its own buffers. *)
type part = Function | Binding

(* [name], holding a buffer, used up in a [part] from outside it; [origin]:
   the macro that made the function, if one did. *)
let from_outside ?(part = Function) name span origin =
  let d =
    match part with
    | Function ->
        Diagnostic.make ~why:"buffer-held" Type span
          (Printf.sprintf
             "a function cannot use up `%s` from outside, since it holds a buffer" name)
        |> Diagnostic.note "a function made inside may read a buffer from outside"
    | Binding ->
        Diagnostic.make ~why:"buffer-held" Type span
          (Printf.sprintf
             "a par/let binding cannot use `%s` from outside, since it holds a \
              buffer"
             name)
  in
  Diagnostic.fail
    (Option.fold origin ~none:d ~some:(fun m ->
         Diagnostic.note (Printf.sprintf "in this use of `%s`" m) d))

(* A name in scope: one that holds no buffer, one that may (an id), one from
   outside the part being checked, or a local function, with the buffers it
   reads from outside, by id. *)
type entry = Plain | Held of int | Outside of int * part | Local of fn * int list

(* [scope] seen from inside a [part]. *)
let outside part scope =
  List.map
    (fun (name, entry) ->
      (name, match entry with Held id | Outside (id, _) -> Outside (id, part) | e -> e))
    scope

(* The name a path of keys starts from: part of a map, lent as the map is. *)
let rec root (e : expr) =
  match e.kind with
  | Var x -> Some x
  | Get { record; _ } -> root record
  | Read { target; path } when List.for_all (function Key _ -> true | At _ -> false) path
    ->
      root target
  | _ -> None

(* What a read after an @ in a branch is said to have used a buffer up by. *)
let after_at = "the code after the @"

(* What the function [e], a view's if [view], does with what it is given;
   [self] is its own name, if it can call itself; [named]: the definition it
   is the value of, and whether that may hold a buffer, as a name the file's
   code set!s may. *)
let check found ?self ?named ?(view = false) (e : expr) =
  let types = Hashtbl.create 16 and names = Hashtbl.create 16 in
  (* The buffers from outside the functions being checked that they read;
     those named in the code after an @; where the function being checked
     starts, its ids being from there on. *)
  let reading = ref [] and touched = ref [] and start = ref 0 in
  (* The state given to a call or change whose other parts are still worked out. *)
  let holding = ref [] in
  let bind (scope, st) name ty =
    if found.held ty = Never then ((name, Plain) :: scope, st)
    else
      let id = Hashtbl.length types in
      Hashtbl.add types id ty;
      Hashtbl.add names id name;
      ((name, Held id) :: scope, Ids.add id None st)
  in
  (* The file's state that [e] names, holding buffers: taken only to be set!
     back, with no @ between, so views, handlers and the prompt find it whole. *)
  let states_own =
    List.fold_left
      (fun acc n ->
        match found.state n with
        | Some ty when found.held ty = Surely ->
            let acc = bind acc n ty in
            Hashtbl.replace names (Hashtbl.length types - 1) (found.shown n);
            acc
        | _ -> acc)
      ([], Ids.empty) (references e)
  in
  let states = List.map (function _, Held id -> id | _ -> -1) (fst states_own) in
  let own_state n = List.mem_assoc n (fst states_own) in
  let state_id scope x =
    match List.assoc_opt x scope with
    | Some (Held id) when List.mem id states -> Some id
    | _ -> None
  in
  (* The state taken, and where, in [st]. *)
  let taken st =
    List.filter_map
      (fun id ->
        match Ids.find_opt id st with
        | Some (Some (_, span)) -> Some (id, span)
        | _ -> None)
      states
  in
  (* At the end of [e], the state set back. *)
  let set_back st =
    match (taken st, named) with
    | (id, span) :: _, Some (name, may_hold) ->
        Diagnostic.fail
          (Diagnostic.make ~why:"buffer-held" Type span
             (Printf.sprintf "`%s` and `%s` would share `%s`'s buffers" (found.shown name)
                (Hashtbl.find names id) (Hashtbl.find names id))
          |> Diagnostic.note
               (if may_hold then "buffer/copy copies a buffer"
                else "buffer/freeze gives a copy as a vector"))
    | (id, span) :: _, None ->
        Diagnostic.fail
          (Diagnostic.make ~why:"buffer-held" Type span
             (Printf.sprintf "takes `%s`, and never sets it back" (Hashtbl.find names id))
          |> Diagnostic.note
               "the file's state holds buffers: code takes one only to set! it back")
    | [], _ -> ()
  in
  (* [name] used up [by] someone, or only read. The state gives each id what
     used it up, and where, once something has. What maybe holds a buffer
     holds none once used twice. *)
  let use scope st name (span : Reader.span) ~by ~origin =
    match List.assoc_opt name scope with
    | Some (Held id) when found.held (Hashtbl.find types id) <> Never -> (
        let ty = Hashtbl.find types id in
        touched := id :: !touched;
        match (Ids.find id st, by) with
        | Some (who, (first : Reader.span)), _
          when who = after_at && found.held ty = Surely ->
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-used-up" Type span
                 (Printf.sprintf
                    "a read of `%s` after the @ on line %d, inside a branch, holds it \
                     until the task ends"
                    name (found.line first.start))
              |> Diagnostic.mark first "this @"
              |> Diagnostic.note "read it before the branch, and use what was read after")
        | Some (who, (first : Reader.span)), _ ->
            if found.held ty = Surely then
              Diagnostic.fail
                (Diagnostic.make Type span
                   (Printf.sprintf "`%s` is %s, and %s used it up before this" name
                      (if found.task_of ty <> None then "a task holding a buffer"
                       else "a buffer")
                      who)
                |> Diagnostic.mark first "used up here"
                |> Diagnostic.why "buffer-used-up"
                |> Diagnostic.note
                     (if found.task_of ty <> None then "a task holding a buffer runs once"
                      else
                        "a buffer changes in place, so one place holds it: buffer/freeze \
                         makes a vector to share"));
            found.no_buffer ty
              (Printf.sprintf "`%s` is used twice, at line %d, so it cannot be a buffer"
                 name (found.line span.start));
            st
        | None, Some who -> Ids.add id (Some (who, span)) st
        | None, None -> st)
    | Some (Outside (id, Function)) when by = None ->
        reading := id :: !reading;
        st
    | Some (Outside (id, part)) ->
        let ty = Hashtbl.find types id in
        if found.held ty = Surely then from_outside ~part name span origin;
        let does = match part with Function -> "uses up" | Binding -> "uses" in
        found.no_buffer ty
          (Printf.sprintf "a %s %s `%s` from outside, at line %d, so it cannot be a buffer"
             (if part = Function then "function" else "par/let binding")
             does name (found.line span.start));
        st
    | _ -> st
  in
  (* The buffers [holds], read by [what], a function that can still be called
     at [span]: none of them used up. *)
  let still st holds what (span : Reader.span) =
    List.iter
      (fun id ->
        match Ids.find_opt id st with
        | Some (Some (who, (first : Reader.span))) ->
            let ty = Hashtbl.find types id and name = Hashtbl.find names id in
            if found.held ty = Surely then
              Diagnostic.fail
                (Diagnostic.make Type span
                   (Printf.sprintf "%s used `%s` up on line %d, and %s still reads it" who
                      name (found.line first.start) what)
                |> Diagnostic.mark first "used up here"
                |> Diagnostic.why "buffer-used-up");
            found.no_buffer ty
              (Printf.sprintf
                 "`%s` is read by a function after its use, at line %d, so it cannot be \
                  a buffer"
                 name (found.line span.start))
        | _ -> ())
      holds
  in
  (* A function reading the buffers [holds] from outside, kept by [who]: it
     could be called after they change. *)
  let kept who (span : Reader.span) holds =
    List.iter
      (fun id ->
        let ty = Hashtbl.find types id and name = Hashtbl.find names id in
        if found.held ty = Surely then
          Diagnostic.fail
            (Diagnostic.make ~why:"buffer-held" Type span
               (if who = "`fn`" then
                  Printf.sprintf "gives back a function that reads `%s`" name
                else Printf.sprintf "%s keeps a function that reads `%s`" who name)
            |> Diagnostic.note
                 "a function reading a buffer from outside is called, or given to a \
                  call, where it is made");
        found.no_buffer ty
          (Printf.sprintf
             "a function kept at line %d reads `%s`, so it cannot be a buffer"
             (found.line span.start) name))
      holds
  in
  (* The function given as argument [i] of [callee] reads what [fn] needs. *)
  let fits callee (fn : fn) i reads (e : expr) =
    match List.assoc_opt i fn.lends with
    | Some wanted -> (
        match List.find_opt (fun j -> not (List.mem j reads)) wanted with
        | Some j ->
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-used-up" Type e.span
                 (Printf.sprintf
                    "%s takes a function that only reads its argument %d, and this one \
                     takes it"
                    callee (j + 1)))
        | None -> ())
    | None -> ()
  in
  (* Each branch from the same state; after them, a buffer is used up if one
     branch used it. *)
  let either = function
    | first :: rest ->
        let first_use _ a b = Some (if a = None then b else a) in
        List.fold_left (Ids.union first_use) first rest
    | [] -> invalid_arg "either"
  in
  (* The type of a task given to task/map or task/and-then, where known. *)
  let type_of scope (e : expr) =
    match e.kind with
    | Var x -> (
        match List.assoc_opt x scope with
        | Some (Held id) -> Some (Hashtbl.find types id)
        | _ -> None)
    | Call _ | Task_of _ -> Some (found.got e)
    | _ -> None
  in
  (* The task the call [e] makes holds what the task [t] it is given holds. *)
  let holds_too scope e t =
    match type_of scope t with
    | Some ty when found.held ty = Surely -> found.hold_task e
    | Some ty when found.held ty = Either -> found.same_kind ty e
    | _ -> ()
  in
  let rec vars acc (p : pattern) =
    match p.pat with
    | PVar x -> bind acc x (found.pattern p)
    | PCtor (_, ps) | PVector ps -> List.fold_left vars acc ps
    | _ -> acc
  in
  (* [who] gets the value of [e]; [origin]: the macro that made the function
     being checked, if one did. *)
  let rec walk ~origin scope st who (e : expr) =
    let walk' = walk ~origin scope and together' = together ~origin scope in
    match e.kind with
    | Var x -> (
        match List.assoc_opt x scope with
        | Some (Local (_, (_ :: _ as holds))) ->
            kept who e.span holds;
            st
        | _ -> use scope st x e.span ~by:(Some who) ~origin)
    | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ | Quote _ -> st
    | Vector items -> (
        let st = together' st "a vector" items in
        let why = "a vector cannot hold a buffer" in
        match found.held (found.got e) with
        | Surely ->
            let at = match items with i :: _ -> i.span | [] -> e.span in
            Diagnostic.fail (Diagnostic.make ~why:"buffer-held" Type at why)
        | Never -> st
        | _ ->
            found.no_buffer (found.got e) why;
            st)
    | Record fields -> together' st "a map" (List.map snd fields)
    | Get { record = { kind = Var n; _ }; _ } when Analyze.joined n -> st
    | Get { key; record } -> together' st ("`:" ^ key ^ "`") [ record ]
    | Read { target; path } ->
        let by = if found.held (found.got e) = Never then None else Some "`get`" in
        changed ~origin scope st target path [] by
    | Set { target; path; value } ->
        changed ~origin scope st target path [ value ] (Some "`set`")
    | Update { target; path; func } ->
        changed ~origin scope st target path [ func ] (Some "`update`")
    | Change { target = { kind = Var t; _ }; value } -> (
        (match value.kind with
        | Var v when v <> t && state_id scope v <> None ->
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-held" Type value.span
                 (Printf.sprintf "`%s` and `%s` would share `%s`'s buffers" t v v)
              |> Diagnostic.note "buffer/copy copies a buffer")
        | _ -> ());
        let st = walk' st "`set!`" value in
        match state_id scope t with Some id -> Ids.add id None st | None -> st)
    | Change { value; _ } -> walk' st "`set!`" value
    | Send x -> walk' st "`send!`" x
    | Fn l ->
        kept who e.span (snd (lambda scope e l));
        st
    | Par_let { bindings; body } ->
        let part = outside Binding scope in
        let scope, st =
          List.fold_left
            (fun acc ((b : binding), v) ->
              bind (fst acc, walk ~origin part (snd acc) "`par/let`" v) b.name
                (found.binding b))
            (scope, st) bindings
        in
        walk ~origin scope st who body
    | Let { bindings; body; how } ->
        let scope, st =
          List.fold_left
            (fun (scope, st) ((b : binding), (v : expr)) ->
              match v.kind with
              | Fn l ->
                  let self = if how = Recursive then Some b.name else None in
                  let fn, holds = settle ?self scope v l in
                  still st holds ("`" ^ b.name ^ "`") v.span;
                  ((b.name, Local (fn, holds)) :: scope, st)
              | _ ->
                  let st = walk ~origin scope st "`let`" v in
                  bind (scope, st) b.name (found.binding b))
            (scope, st) bindings
        in
        walk ~origin scope st who body
    | If { condition; then_branch; else_branch } ->
        let st = walk' st "`if`" condition in
        either [ walk' st who then_branch; walk' st who else_branch ]
    | Match { scrutinee; clauses } ->
        let st = walk' st "`match`" scrutinee in
        either
          (List.map
             (fun (p, body) ->
               let scope, st = vars (scope, st) p in
               walk ~origin scope st who body)
             clauses)
    | Call
        {
          func = { kind = Var "task/and-then"; _ };
          args = [ task; { kind = Fn l; origin = Some "@"; _ } ];
        }
      when e.origin = Some "@" ->
        let st = walk' st "`@`" task in
        (match taken st with
        | (id, span) :: _ ->
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-held" Type e.span
                 (Printf.sprintf
                    "`%s` is taken across this @, while the view and the other handlers \
                     may read it"
                    (Hashtbl.find names id))
              |> Diagnostic.mark span "taken here")
        | [] -> ());
        let st, held = after ~origin scope st who e l in
        if held then found.hold_task e else holds_too scope e task;
        st
    | Call { func; args } ->
        let callee, fn =
          match func.kind with
          | Var f -> (
              ( "`" ^ found.shown f ^ "`",
                match List.assoc_opt f scope with
                | Some (Local (fn, holds)) ->
                    still st holds ("`" ^ f ^ "`") func.span;
                    reading := holds @ !reading;
                    fn
                | Some _ -> takes
                | None -> found.fn f ))
          | Fn l ->
              ignore (lambda scope func l);
              ("a call", takes)
          | _ -> ("a call", takes)
        in
        let st = match func.kind with Var _ | Fn _ -> st | _ -> walk' st "a call" func in
        let st = together ~origin ~fn ~call:e scope st callee args in
        (match (func.kind, taken st @ !holding) with
        | Var f, (id, span) :: _ when String.ends_with ~suffix:"!" f ->
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-held" Type func.span
                 (Printf.sprintf "`%s` is taken, and %s may change it"
                    (Hashtbl.find names id) callee)
              |> Diagnostic.mark span "taken here")
        | _ -> ());
        (match (func.kind, args) with
        | Var ("task/map" | "task/and-then"), t :: _ -> holds_too scope e t
        | Var "task/succeed", [ x ] -> (
            (* The task holds what it gives. *)
            let gives = Option.get (found.task_of (found.got e)) in
            match found.held gives with
            | Surely -> found.hold_task e
            | Never -> ()
            | _ ->
                found.no_buffer gives
                  (Printf.sprintf
                     "a task holds what task/succeed gives it, at line %d, so it cannot \
                      be a buffer"
                     (found.line x.span.start)))
        | _ -> ());
        st
    | Quasi q ->
        let rec template st = function
          | Unquote x -> walk' st "`~`" x
          | Coll (_, items) ->
              List.fold_left
                (fun st -> function
                  | Item q -> template st q | Splice x -> walk' st "`~@`" x)
                st items
          | Leaf _ | Gensym _ -> st
        in
        template st q
    | Await x | Task_of x | Run x | Copy { value = x; _ } -> walk' st who x
  (* [es] given together to [who]: each in turn, then the names among them
     used up as [who] runs, so a read in a later one comes before. [fn] says
     which [who] only reads; a function given reads what it holds as [who]
     runs, and [call] may not give it back. *)
  and together ~origin ?(fn = takes) ?call scope st who es =
    let es = List.mapi (fun i e -> (i, e)) es in
    let reads i = List.mem i fn.reads in
    let lent = ref [] in
    let given i (e : expr) (f : fn) holds =
      fits who fn i f.reads e;
      if holds <> [] then lent := holds @ !lent
    in
    let was = !holding in
    holding :=
      List.filter_map
        (fun (i, (e : expr)) ->
          match (e.kind, reads i) with
          | Var x, false -> Option.map (fun id -> (id, e.span)) (state_id scope x)
          | _ -> None)
        es
      @ was;
    let st =
      List.fold_left
        (fun st (i, (e : expr)) ->
          match (e.kind, call) with
          | Var x, _ ->
              (match (List.assoc_opt x scope, call) with
              | Some (Local (_, (_ :: _ as holds))), None -> kept who e.span holds
              | Some (Local (f, holds)), _ ->
                  reading := holds @ !reading;
                  given i e f holds
              | Some _, _ -> given i e takes []
              | None, _ -> given i e (found.fn x) []);
              st
          | Fn l, Some _ ->
              let f, holds = lambda scope e l in
              given i e f holds;
              st
          | _ when reads i && root e <> None -> st
          | _ -> walk ~origin scope st who e)
        st es
    in
    holding := was;
    let before = st in
    let st =
      List.fold_left
        (fun st (i, (e : expr)) ->
          match (e.kind, root e) with
          | Var x, _ ->
              use scope st x e.span ~by:(if reads i then None else Some who) ~origin
          | _, Some x when reads i -> use scope st x e.span ~by:None ~origin
          | _ -> st)
        st es
    in
    if !lent <> [] then (
      (* What the call itself uses up, its function can't read. *)
      List.iter
        (fun id ->
          match (Ids.find_opt id before, Ids.find_opt id st) with
          | Some None, Some (Some (_, (span : Reader.span)))
            when found.held (Hashtbl.find types id) = Surely ->
              let name = Hashtbl.find names id in
              Diagnostic.fail
                (Diagnostic.make ~why:"buffer-used-up" Type span
                   (Printf.sprintf
                      "%s takes `%s`, and the function given with it reads `%s`" who name
                      name))
          | _ -> ())
        !lent;
      let call = Option.get call in
      still st !lent "the function given here" call.span;
      if found.gives_fn call then
          Diagnostic.fail
            (Diagnostic.make ~why:"buffer-held" Type call.span
               (Printf.sprintf
                  "%s may give back the function it is given, which reads `%s`" who
                  (Hashtbl.find names (List.hd !lent)))));
    st
  (* The code after an @, the function [l] the call [e] gives it to: part of
     its function, it may hold the function's buffers, which the task then
     holds, using them up. It can't hold one from outside the function. *)
  and after ~origin scope st who (e : expr) (l : lambda) =
    let from = Hashtbl.length types and was = (!touched, !reading) in
    touched := [];
    reading := [];
    let scope, st =
      List.fold_left
        (fun acc (p : binding) -> bind acc p.name (found.binding p))
        (scope, st) l.params
    in
    let st = walk ~origin scope st who l.body in
    let mine = !touched @ !reading in
    touched := !touched @ fst was;
    reading := !reading @ snd was;
    let held = ref false in
    let st =
      List.fold_left
        (fun st id ->
          let ty = Hashtbl.find types id and name = Hashtbl.find names id in
          let line = found.line e.span.start in
          if found.held ty = Surely && id < !start then
            Diagnostic.fail
              (Diagnostic.make ~why:"buffer-held" Type e.span
                 (Printf.sprintf
                    "the code after this @ reads `%s`, a buffer from outside its function"
                    name));
          if found.held ty = Surely then (
            held := true;
            match Ids.find_opt id st with
            | Some None -> Ids.add id (Some (after_at, e.span)) st
            | _ -> st)
          else (
            found.no_buffer ty
              (Printf.sprintf
                 "the code after the @ at line %d holds `%s`, so it cannot be a buffer"
                 line name);
            st))
        st
        (List.sort_uniq compare
           (List.filter (fun id -> id < from && not (List.mem id states)) mine))
    in
    (st, !held)
  (* get, set and update: the target, the path and the last argument,
     then the target is read, or used up [by] the change. *)
  and changed ~origin scope st (target : expr) path last by =
    let who = Option.value by ~default:"`get`" in
    let st = match target.kind with Var _ -> st | _ -> walk ~origin scope st who target in
    let was = !holding in
    (match (target.kind, by) with
    | Var x, Some _ ->
        Option.iter (fun id -> holding := (id, target.span) :: was) (state_id scope x)
    | _ -> ());
    let st =
      List.fold_left
        (fun st -> function At i -> walk ~origin scope st who i | Key _ -> st)
        st path
    in
    let st = List.fold_left (fun st v -> walk ~origin scope st who v) st last in
    holding := was;
    match target.kind with Var x -> use scope st x target.span ~by ~origin | _ -> st
  (* A function's body, from its parameters: what it holds from outside is
     outside. Gives what it does with its parameters, of those that may hold
     a buffer, and the buffers it reads from outside. *)
  and lambda ?own scope (fn : expr) (l : lambda) =
    (* A handler's body finds the state whole. *)
    let own =
      match own with
      | Some o -> o
      | None -> if fn.origin = Some "on" then states_own else ([], Ids.empty)
    in
    let around = !reading and outer = !start in
    start := Hashtbl.length types;
    reading := [];
    let scope, st =
      List.fold_left
        (fun acc (p : binding) ->
          match marks p.written with
          | [] -> bind acc p.name (found.binding p)
          | reads -> ((p.name, Local ({ takes with reads }, [])) :: fst acc, snd acc))
        (fst own @ outside Function scope, snd own) l.params
    in
    let st = walk ~origin:fn.origin scope st "`fn`" l.body in
    if fst own <> [] then set_back st;
    let holds = List.sort_uniq compare (List.filter (fun id -> id < !start) !reading) in
    reading := holds @ around;
    start := outer;
    let reads =
      List.concat
        (List.mapi
           (fun i (p : binding) ->
             match List.assoc p.name scope with
             | Held id
               when Ids.find id st = None && found.held (Hashtbl.find types id) >= Either
               ->
                 [ i ]
             | _ -> [])
           l.params)
    in
    let lends =
      List.concat
        (List.mapi
           (fun i (p : binding) -> match marks p.written with [] -> [] | m -> [ (i, m) ])
           l.params)
    in
    ({ reads; lends }, holds)
  (* A function that calls itself reads what it reads, assuming its calls to
     itself read all they can: fewer and fewer, until that holds. *)
  and settle ?self ?own scope fn l =
    let rec go assumed =
      let inner =
        Option.fold self ~none:scope ~some:(fun n ->
            (n, Local ({ takes with reads = assumed }, [])) :: scope)
      in
      let ((f, _) as result) = lambda ?own inner fn l in
      if self = None || f.reads = assumed then result else go f.reads
    in
    go (List.mapi (fun i _ -> i) l.params)
  in
  match e.kind with
  (* What a view gives, the window reads at once. *)
  | Fn l when view && Option.fold (root l.body) ~none:false ~some:own_state -> takes
  | Fn l -> fst (settle ?self ~own:states_own [] e l)
  | Var f when found.state f = None -> found.fn f
  (* The prompt reads the state it gives back, which it keeps as a vector. *)
  | _ when named = None && Option.fold (root e) ~none:false ~some:own_state ->
      takes
  | _ ->
      set_back (walk ~origin:None (fst states_own) (snd states_own) "`fn`" e);
      takes
