(* Rewrites of a checked program's tree that both printers make: a function
   copied at the types of one use, its names made new, a local function told
   the one set of number types it is used at. *)

open Ast

let p = Printf.sprintf

(* What the checker knows of the program's names and types; each printer sets it. *)
let env = ref Infer.empty_env

let has_var = Types.has_var

(* What the variables of [pattern] are in [given]; a row's tail is the keys left.
   A type with variables of its own counts only where [vars] allows it. *)
let rec bind_types ?(vars = false) acc (pattern : Types.t) (given : Types.t) =
  let bind_types = bind_types ~vars in
  match (pattern, given) with
  | Var v, t ->
      if List.mem_assoc v acc || (has_var t && not vars) then acc else (v, t) :: acc
  (* A buffer is a vector to types. *)
  | Con (("Vector" | "Buffer"), [ p ]), Con (("Vector" | "Buffer"), [ g ]) ->
      bind_types acc p g
  | Con (a, ps), Con (b, gs) when a = b && List.length ps = List.length gs ->
      List.fold_left2 bind_types acc ps gs
  | Fun (ps, r, _), Fun (gs, g, _) when List.length ps = List.length gs ->
      bind_types (List.fold_left2 bind_types acc ps gs) r g
  | Record r, Record g -> bind_types acc r g
  | Row_extend _, _ ->
      let rec split = function
        | Types.Row_extend (k, t, rest) ->
            let fs, tail = split rest in
            ((k, t) :: fs, tail)
        | t -> ([], t)
      in
      let pf, ptail = split pattern and gf, gtail = split given in
      let field acc (k, t) =
        match (t, List.assoc_opt k gf) with
        | Types.Con (m, _), Some (Types.Con (n, _) as g) when m = n -> bind_types acc t g
        | Con ("macro/Maybe", [ v ]), Some g -> bind_types acc v (Types.there g)
        | Con ("macro/Maybe", [ v ]), None when gtail = Row_empty ->
            bind_types acc v Types.gone
        | _, Some g -> bind_types acc t g
        | _, None -> acc
      in
      let acc = List.fold_left field acc pf in
      let left =
        List.fold_right
          (fun (k, t) rest ->
            if List.mem_assoc k pf then rest else Types.Row_extend (k, t, rest))
          gf gtail
      in
      bind_types acc ptail left
  | _ -> acc

(* The type of [name] where [e] first uses it. *)
let rec find_var name (e : expr) =
  match e.kind with
  | Var n when n = name -> ( match e.typed with Type t -> Some t | _ -> None)
  | _ -> List.find_map (find_var name) (Ast.children e)

(* [e] with [f] applied to the expressions directly inside it, in the order they
   run, as a new node. *)
let map_children f (e : expr) =
  let step = function At x -> At (f x) | k -> k in
  let kind =
    match e.kind with
    | Vector xs -> Vector (List.map f xs)
    | Record fs -> Record (List.map (fun (k, v) -> (k, f v)) fs)
    | Get g -> Get { g with record = f g.record }
    | Read { target; path } ->
        let target = f target in
        Read { target; path = List.map step path }
    | Set { target; path; value } ->
        let target = f target in
        let path = List.map step path in
        Set { target; path; value = f value }
    | Fn l -> Fn { l with body = f l.body }
    | Let { bindings; body; how } ->
        let bindings = List.map (fun (b, v) -> (b, f v)) bindings in
        Let { bindings; body = f body; how }
    | If { condition; then_branch; else_branch } ->
        let condition = f condition in
        let then_branch = f then_branch in
        If { condition; then_branch; else_branch = f else_branch }
    | Match { scrutinee; clauses } ->
        let scrutinee = f scrutinee in
        Match { scrutinee; clauses = List.map (fun (q, b) -> (q, f b)) clauses }
    | Call { func; args } ->
        let func = f func in
        Call { func; args = List.map f args }
    | Copy c -> Copy { c with value = f c.value }
    | k -> k
  in
  { e with kind }

(* The names [e] uses and does not bind itself. *)
let rec free (e : expr) =
  let without ns = List.filter (fun n -> not (List.mem n ns)) in
  match e.kind with
  | Var n -> [ n ]
  | Let { bindings; body; how } ->
      let bound = List.map (fun ((b : binding), _) -> b.name) bindings in
      if how = Recursive then
        without bound (List.concat_map (fun (_, v) -> free v) bindings @ free body)
      else
        List.fold_right
          (fun ((b : binding), v) rest -> free v @ without [ b.name ] rest)
          bindings (free body)
  | Fn l -> without (List.map (fun (b : binding) -> b.name) l.params) (free l.body)
  | Match { scrutinee; clauses } ->
      free scrutinee @ List.concat_map (fun (q, b) -> without (names q) (free b)) clauses
  | _ -> List.concat_map free (Ast.children e)

(* Names the printer makes start with #, as no name of a program can: #x~3 is
   written x. *)
let base_name n = Str.global_replace (Str.regexp "#\\|~[0-9]+") "" (Reader.written n)
let made = ref 0

let made_name base =
  incr made;
  p "#%s~%d" (base_name base) !made

let binding_of (e : expr) name : binding = { name; name_span = e.span; written = None }

let let_ ?(how = Names) bs (body : expr) =
  List.fold_right
    (fun b (body : expr) -> { body with kind = Let { bindings = [ b ]; body; how } })
    bs body

(* [e] with the copies the checker placed before calls and functions made
   written in, for a printer: of the parts of a call's arguments it writes, of
   each element of one, and of the parts of the file's state it, or the
   function made, may change, once what the call is given has been read. *)
let rec copies_written (e : expr) =
  let go = copies_written in
  let e =
    match e.kind with
    | Update u ->
        let path = List.map (function At x -> At (go x) | k -> k) u.path in
        { e with kind = Update { target = go u.target; path; func = go u.func } }
    | Change c -> { e with kind = Change { c with value = go c.value } }
    | Send x -> { e with kind = Send (go x) }
    | Task_of x -> { e with kind = Task_of (go x) }
    | Run x -> { e with kind = Run (go x) }
    | Par_let { bindings; body } ->
        let bindings = List.map (fun (b, v) -> (b, go v)) bindings in
        { e with kind = Par_let { bindings; body = go body } }
    | _ -> map_children go e
  in
  let cs = Option.value !(e.copies) ~default:[] in
  let copy ?(rerun = false) (value : expr) keys all =
    let c = Ast.fresh value.span (Copy { value; keys; all; rerun }) in
    c.typed <- value.typed;
    c
  in
  let states = List.filter_map (function State (x, _) -> Some x | _ -> None) cs in
  let read_first (a : expr) =
    match a.kind with
    | Var x -> List.mem x states
    | Int _ | Hex _ | Float _ | Bool _ | Str _ | Fn _ -> false
    | _ -> states <> []
  in
  let e, first =
    match e.kind with
    | Call { func; args = [ first; ({ kind = Fn l; _ } as fn) ] }
      when Ast.delayed e <> None ->
        let given = function
          | Rerun { name; keys; all } ->
              let value = Ast.fresh e.span (Var name) in
              Some (binding_of e name, copy ~rerun:true value keys all)
          | _ -> None
        in
        let body = let_ (List.filter_map given cs) l.body in
        let fn = { fn with kind = Fn { l with body } } in
        ({ e with kind = Call { func; args = [ first; fn ] } }, [])
    | Call { func; args } ->
        let arg i a =
          let a =
            List.fold_left
              (fun a -> function
                | Arg (j, keys) when i = j -> copy a keys false
                | Each j when i = j -> copy a [] true
                | _ -> a)
              a cs
          in
          if read_first a then
            let n = made_name "given" in
            ({ a with kind = Var n }, [ (binding_of a n, a) ])
          else (a, [])
        in
        let args, first = List.split (List.mapi arg args) in
        ({ e with kind = Call { func; args } }, List.concat first)
    | _ -> (e, [])
  in
  let_ first
  @@ List.fold_left
    (fun e -> function
      | State (x, keys) ->
          let state = Ast.fresh e.span (Var x) in
          let value = copy state keys false in
          let set = Ast.fresh e.span (Change { target = state; value }) in
          set.typed <- Type Types.unit;
          let_ [ (binding_of e (made_name "_"), set) ] e
      | _ -> e)
    e cs

(* The program's forms, as `vastra build` gives them, with their copies
   written in. *)
let copies_in entries =
  let go = copies_written in
  let top = function
    | Def d -> Def { d with value = go d.value }
    | Expr e -> Expr (go e)
    | On o -> On { o with handler = go o.handler }
    | View v -> View { v with place = go v.place; draw = go v.draw }
    | t -> t
  in
  List.map (fun (t, outcome, shown) -> (top t, outcome, shown)) entries

let given = Types.given

(* [t] as [ty] makes it, where it is what a node is typed. *)
let retype ty t = match (ty (Type t : typed) : typed) with Type t -> t | _ -> t

(* [typed] with the types [subst] gives variables. *)
let retyped subst (typed : typed) =
  match typed with
  | Type t -> (Type (with_types subst t) : typed)
  | Literal n -> Literal (told_with subst n)
  | Use (ns, t) -> Use (List.map (told_with subst) ns, with_types subst t)
  | t -> t

(* The clauses of a match on types that take a value of type [value], up to one that
   always does, each with the types in it, once what the match goes by of that type is
   known. *)
let rec taking ty value = function
  | [] -> Some []
  | (({ takes = None; _ } : pattern), _) as c :: _ -> Some [ (c, []) ]
  | (({ takes = Some (_, takes); _ }, body) as c) :: rest -> (
      let takes = retype ty takes in
      let shape n args =
        match Infer.Env.find_opt n !env.types with
        | Some { Infer.shape = Some t; holds_itself = true; _ } -> Some (given args t)
        | _ -> None
      in
      match Types.fit ~shape value takes with
      | Some ([], own) when passes body ->
          Option.map (fun more -> (c, own) :: more) (taking ty value rest)
      | Some ([], own) -> Some [ (c, own) ]
      | Some _ -> None
      | None -> taking ty value rest)

let on_types clauses = List.exists (fun ((q : pattern), _) -> q.takes <> None) clauses

(* The same for each type that the value can have, an error that can have several. *)
let taking_each ty clauses =
  let value ((q : pattern), _) = Option.map fst q.takes in
  let its = Types.each_error (retype ty (Option.get (List.find_map value clauses))) in
  let all = List.map (fun t -> taking ty t clauses) its in
  if List.mem None all then None else Some (List.map Option.get all)

(* Whether a match in [e] is still to be told its value's type. *)
let rec asks (e : expr) =
  (match e.kind with Match { clauses; _ } -> on_types clauses | _ -> false)
  || List.exists asks (Ast.children e)

(* [e] as a new copy, with new names for what it binds and its types through
   [ty]; [env] gives each name's replacement. A match on types whose value's type
   is known in the copy is the clause that takes it. *)
let rec renamed ?(origin = fun _ _ -> ()) ty env (e : expr) =
  let fresh env (b : binding) =
    let n = made_name b.name in
    ( (b.name, fun (v : expr) -> { v with kind = Var n; typed = ty v.typed }) :: env,
      { b with name = n } )
  in
  let rec pattern env (q : pattern) =
    match q.pat with
    | PVar n ->
        let n' = made_name n in
        let takes =
          Option.map
            (fun (value, takes) -> (retype ty value, retype ty takes))
            q.takes
        in
        ( (n, fun (v : expr) -> { v with kind = Var n'; typed = ty v.typed }) :: env,
          { q with pat = PVar n'; takes } )
    | PCtor (c, ps) ->
        let env, ps = patterns env ps in
        (env, { q with pat = PCtor (c, ps) })
    | PVector ps ->
        let env, ps = patterns env ps in
        (env, { q with pat = PVector ps })
    | _ -> (env, q)
  and patterns env ps =
    List.fold_left
      (fun (env, acc) q ->
        let env, q = pattern env q in
        (env, acc @ [ q ]))
      (env, []) ps
  in
  let go = renamed ~origin ty in
  let binders env bs =
    List.fold_left
      (fun (env, acc) b ->
        let env, b = fresh env b in
        (env, acc @ [ b ]))
      (env, []) bs
  in
  let taken =
    match e.kind with
    | Match { clauses; _ } when on_types clauses -> taking_each ty clauses
    | _ -> None
  in
  match e.kind with
  (* The last clause left has no test: its match takes every value. *)
  | Match { scrutinee; _ } when taken <> None ->
      let value = go env scrutinee in
      let rec chain named = function
        | [] -> { e with kind = Pass; typed = ty e.typed }
        | (((q : pattern), body), types) :: rest -> (
            let ty typed = retyped types (ty typed) in
            let env = List.map (fun n -> (n, named q ty)) (names q) @ env in
            let go = renamed ~origin ty env in
            match body.kind with
            | If { condition; then_branch; _ } when passes body && rest <> [] ->
                let condition = go condition and then_branch = go then_branch in
                let else_branch = chain named rest in
                let kind = If { condition; then_branch; else_branch } in
                { body with kind; typed = ty body.typed }
            | If { then_branch; _ } when passes body -> go then_branch
            | _ -> go body)
      in
      let named n _ ty (v : expr) = { v with kind = Var n; typed = ty v.typed } in
      let each whole = function
        | [ clauses ] -> chain whole clauses
        | all ->
            let pattern pat =
              { pat; pat_span = e.span; written = None; made = true; takes = None }
            in
            let tagged k p = pattern (PCtor (k, [ p ])) in
            let clause i clauses =
              let n = made_name "why" in
              let given (q : pattern) = (if q.takes = None then whole else named n) q in
              ( Infer.nth_error tagged (List.length all) i (pattern (PVar n)),
                chain given clauses )
            in
            let scrutinee = whole (pattern PWild) Fun.id value in
            let kind = Match { scrutinee; clauses = List.mapi clause all } in
            { e with kind; typed = ty e.typed }
      in
      let all = Option.get taken in
      (match scrutinee.kind with
      | Var x when List.mem_assoc x env ->
          each (fun _ _ _ -> { value with kind = value.kind }) all
      | _ ->
          let name = match all with (((q, _), _) :: _) :: _ -> names q | _ -> [] in
          let n = made_name (match name with n :: _ -> n | [] -> "_") in
          let_ [ (binding_of e n, value) ] (each (named n) all))
  | Var n ->
      let copy =
        match List.assoc_opt n env with
        | Some f -> f e
        | None -> { e with kind = e.kind; typed = ty e.typed }
      in
      origin e copy;
      copy
  | _ ->
      let copy =
        match e.kind with
        | Let { bindings; body; how = Recursive } ->
            let env, bs = binders env (List.map fst bindings) in
            let bindings = List.map2 (fun b (_, v) -> (b, go env v)) bs bindings in
            { e with kind = Let { bindings; body = go env body; how = Recursive } }
        | Let { bindings; body; how } ->
            let env, bindings =
              List.fold_left
                (fun (env, bs) (b, v) ->
                  let v = go env v in
                  let env, b = fresh env b in
                  (env, bs @ [ (b, v) ]))
                (env, []) bindings
            in
            { e with kind = Let { bindings; body = go env body; how } }
        | Fn l ->
            let env, params = binders env l.params in
            { e with kind = Fn { l with params; body = go env l.body } }
        | Match { scrutinee; clauses } ->
            let scrutinee = go env scrutinee in
            let clause (q, b) =
              let env, q = pattern env q in
              (q, go env b)
            in
            { e with kind = Match { scrutinee; clauses = List.map clause clauses } }
        | Par_let { bindings; body } ->
            let values = List.map (fun (_, v) -> go env v) bindings in
            let env, bs = binders env (List.map fst bindings) in
            {
              e with
              kind = Par_let { bindings = List.combine bs values; body = go env body };
            }
        (* The rest bind nothing, but what they hold is copied too. *)
        | Update u ->
            let target = go env u.target in
            let path = List.map (function At x -> At (go env x) | k -> k) u.path in
            { e with kind = Update { target; path; func = go env u.func } }
        | Change c ->
            { e with kind = Change { target = c.target; value = go env c.value } }
        | Send x -> { e with kind = Send (go env x) }
        | Task_of x -> { e with kind = Task_of (go env x) }
        | Await x -> { e with kind = Await (go env x) }
        | Run x -> { e with kind = Run (go env x) }
        | _ -> map_children (go env) e
      in
      copy.typed <- ty e.typed;
      origin e copy;
      copy

(* What the variables of a function or a value with [typed] are at a use of its name. *)
let used_at (use : expr) (typed : typed) =
  match (typed, use.typed) with
  | Generic (vars, t), Use (ns, u) when List.length ns = List.length vars ->
      bind_types ~vars:true (List.combine vars (List.map type_told ns)) t u
  | Type t, Type u -> bind_types ~vars:true [] t u
  | _ -> []

(* The types a call of a function with [typed] and [l] gives its variables: those of
   its use [f], then those of the arguments. *)
let types_of ?result (f : expr) (typed : typed) (l : lambda) (args : expr list) =
  let params =
    match typed with
    | Type (Fun (ps, _, _)) -> List.map Option.some ps
    | _ -> List.map (fun (b : binding) -> find_var b.name l.body) l.params
  in
  let given (a : expr) =
    match a.typed with
    | Type t | Use (_, t) -> Some t
    | Literal (Known n) -> Some (Types.con (Num.name n))
    | _ -> None
  in
  let bind acc p a =
    match (p, given a) with Some p, Some t -> bind_types ~vars:true acc p t | _ -> acc
  in
  let used = used_at f typed in
  let all =
    if List.length params <> List.length args then used
    else List.fold_left2 bind used params args
  in
  (* The call's own type fixes what the arguments don't, such as a map's keys
     it gives back. *)
  let gives = match typed with Type (Fun (_, r, _)) -> Some r | _ -> given l.body in
  Option.fold result ~none:all ~some:(bind all gives)

(* Whether [v], of type [t], is written once for each set of types it is used at: it may
   hold a function of any type, and to make it again changes nothing. *)
let by_use (v : expr) t =
  let rec data (e : expr) =
    match e.kind with
    | Fn _ -> false
    | Var n -> Analyze.is_upper n
    | _ -> List.for_all data (Ast.children e)
  in
  has_var t && not (data v || Ast.acts v)

(* A let of a function of any type, or of a value that holds one, is a let for each set
   of types it is used at: what the function prints and compares, its literals,
   arithmetic and matches, know them. *)
let rec local_types (e : expr) =
  let e = map_children local_types e in
  match e.kind with
  | Let ({ bindings = [ (b, v) ]; body; _ } as l) ->
      let rec elsewhere t (e : expr) =
        (match (e.kind, e.typed) with Var n, Type u -> n = b.name && u <> t | _ -> false)
        || List.exists (elsewhere t) (Ast.children e)
      in
      let told, splits =
        match (v.kind, v.typed) with
        | Fn _, Generic _ -> (true, true)
        | _, Type t -> (false, by_use v t && elsewhere t body)
        | _ -> (false, false)
      in
      if not splits then e
      else
        let made = ref [] in
        let untold (e : expr) = if told then { e with typed = Untyped } else e in
        let named n (use : expr) = untold { use with kind = Var n } in
        let used (use : expr) =
          let types = List.sort compare (used_at use v.typed) in
          if not (List.mem_assoc types !made) then
            made := (types, made_name b.name) :: !made;
          named (List.assoc types !made) use
        in
        let body = renamed Fun.id [ (b.name, used) ] body in
        let copy (types, n) =
          (binding_of v n, untold (renamed (retyped types) [ (b.name, named n) ] v))
        in
        (* One nothing uses is never told, so there is nothing to write. *)
        if !made = [] then body else let_ ~how:l.how (List.rev_map copy !made) body
  | _ -> e

(* The calls to each name, and the names used other than called. *)
let uses entries =
  let calls = Hashtbl.create 64 and as_value = Hashtbl.create 64 in
  let rec count (e : expr) =
    match e.kind with
    | Call { func = { kind = Var n; _ }; args } ->
        Hashtbl.replace calls n (1 + Option.value (Hashtbl.find_opt calls n) ~default:0);
        List.iter count args
    | Var n -> Hashtbl.replace as_value n ()
    | _ -> List.iter count (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = e; _ } | Expr e | On { handler = e; _ } -> count e
      | View { place; draw; _ } ->
          count place;
          count draw
      | _ -> ())
    entries;
  (calls, as_value)

(* The arguments of each call [self] makes to itself at the end. *)
let rec self_args self (e : expr) =
  match e.kind with
  | Call { func = { kind = Var n; _ }; args } when n = self -> [ args ]
  | If { then_branch; else_branch; _ } ->
      self_args self then_branch @ self_args self else_branch
  | Match { clauses; _ } -> List.concat_map (fun (_, b) -> self_args self b) clauses
  | Let { body; _ } | Par_let { body; _ } -> self_args self body
  | _ -> []

(* Whether [n], with the [uses] given, is called from one place besides its
   calls to itself at the end, and never used as a value: a loop a printer may
   write out there, where a record it gives back can be its fields. *)
let called_once (calls, as_value) n (l : lambda) =
  (not (Hashtbl.mem as_value n))
  && Hashtbl.find_opt calls n = Some (1 + List.length (self_args n l.body))

(* Whether [e] binds [x] again somewhere inside. *)
let rec rebinds x (e : expr) =
  (match e.kind with
    | Let { bindings; _ } | Par_let { bindings; _ } ->
        List.exists (fun ((b : binding), _) -> b.name = x) bindings
    | Fn l -> List.exists (fun (b : binding) -> b.name = x) l.params
    | Match { clauses; _ } -> List.exists (fun (pat, _) -> List.mem x (names pat)) clauses
    | _ -> false)
  || List.exists (rebinds x) (Ast.children e)

(* The ways out of [e], other than calls to [self]. *)
let rec exits self (e : expr) =
  match e.kind with
  | Call { func = { kind = Var n; _ }; _ } when n = self -> []
  | If { then_branch; else_branch; _ } -> exits self then_branch @ exits self else_branch
  | Let { body; _ } | Par_let { body; _ } -> exits self body
  | Match { clauses; _ } -> List.concat_map (fun (_, b) -> exits self b) clauses
  | _ -> [ e ]

(* The keys of the record each of [ways] out gives, if every one gives one. *)
let record_keys ways =
  let keys (e : expr) =
    match e.kind with
    | Record fs -> Some (List.sort compare (List.map fst fs))
    | _ -> None
  in
  match List.map keys ways with
  | Some ks :: rest when List.for_all (( = ) (Some ks)) rest -> Some ks
  | _ -> None

let rec size (e : expr) = List.fold_left (fun n c -> n + size c) 1 (Ast.children e)

let rec mentions x (e : expr) =
  (match e.kind with Var n -> n = x | _ -> false)
  || List.exists (mentions x) (Ast.children e)

(* What can be written out where it is called: no tasks, no changes of names. *)
let rec plain (e : expr) =
  (match e.kind with
    | Quote _ | Quasi _ | Await _ | Task_of _ | Run _ | Update _ | Change _ | Send _
    | Par_let _ ->
        false
    | _ -> true)
  && List.for_all plain (Ast.children e)

(* The names set! changes in [entries]. *)
let changed entries =
  List.concat_map
    (fun (top, _, _) ->
      match top with
      | Def { value = e; _ } | Expr e | On { handler = e; _ } -> changes e
      | _ -> [])
    entries

(* Those of the entries being printed. *)
let changing = ref []

let rec makes_fn (e : expr) =
  (match e.kind with Fn _ -> true | _ -> false) || List.exists makes_fn (Ast.children e)

(* The lets and body that call [l] with [args]: an argument that is not a name or a
   literal is named first, in order, and so is a name that may change before [l] reads
   it: in another argument, in [l], or before a function it makes runs. [env] gives
   other names' replacements. *)
let called ?(env = []) ty (l : lambda) args =
  let later = List.exists Ast.acts (l.body :: args) || makes_fn l.body in
  let changes = function Var n -> later && List.mem n !changing | _ -> false in
  let env, bs =
    List.fold_left2
      (fun (env, bs) (b : binding) (a : expr) ->
        match a.kind with
        | (Var _ | Int _ | Hex _ | Float _ | Bool _ | Str _)
          when not (changes a.kind) ->
            ((b.name, fun (_ : expr) -> { a with kind = a.kind }) :: env, bs)
        | _ ->
            let n = made_name b.name in
            let named (v : expr) = { v with kind = Var n; typed = a.typed } in
            ((b.name, named) :: env, bs @ [ (binding_of a n, a) ]))
      (env, []) l.params args
  in
  (bs, renamed ty env l.body)

(* A call to one of [small]'s functions is its body, written out there. Each
   call's numbers then have ranges of their own, and a map it gives back can be
   its fields. [scope]: the local names where the call is; a body that means
   something else by one of them stays a call. *)
let rec inline small stack scope (e : expr) =
  let go = inline small stack in
  match e.kind with
  | Call { func = { kind = Var f; _ } as func; args } -> (
      let args = List.map (go scope) args in
      match Hashtbl.find_opt small f with
      | Some (typed, (l : lambda))
        when (not (List.mem f scope || List.mem f stack))
             && List.length l.params = List.length args
             && List.for_all
                  (fun n ->
                    (not (List.mem n scope))
                    || List.exists (fun (b : binding) -> b.name = n) l.params)
                  (free l.body)
             (* a function generic over numbers needs the types of this use *)
             &&
             match (typed, func.typed) with
             | Generic (vars, _), Use (ns, _) -> List.length vars = List.length ns
             | Generic _, _ -> false
             | _ -> true ->
          let bs, body = called (retyped (types_of ~result:e func typed l args)) l args in
          let scope = List.map (fun ((b : binding), _) -> b.name) bs @ scope in
          let_ bs (inline small (f :: stack) scope body)
      | _ -> { e with kind = Call { func; args } })
  | Let { bindings; body; how } ->
      let scope, bindings =
        List.fold_left
          (fun (scope, bs) ((b : binding), v) ->
            let inner = b.name :: scope in
            (inner, bs @ [ (b, go (if how = Recursive then inner else scope) v) ]))
          (scope, []) bindings
      in
      { e with kind = Let { bindings; body = go scope body; how } }
  | Fn l ->
      {
        e with
        kind =
          Fn
            {
              l with
              body = go (List.map (fun (b : binding) -> b.name) l.params @ scope) l.body;
            };
      }
  | Match { scrutinee; clauses } ->
      let scrutinee = go scope scrutinee in
      {
        e with
        kind =
          Match
            {
              scrutinee;
              clauses = List.map (fun (q, b) -> (q, go (names q @ scope) b)) clauses;
            };
      }
  | Par_let _ | Quasi _ | Task_of _ | Await _ | Run _ | Update _ | Change _ | Send _ -> e
  | _ -> map_children (go scope) e

(* A call to local function [f] is its body, written out there, where each name
   the body uses means what it did where [f] was defined: [scope] holds the
   names bound since. *)
let rec local_calls f typed (l : lambda) scope (e : expr) =
  let go = local_calls f typed l in
  let param n = List.exists (fun (b : binding) -> b.name = n) l.params in
  let same n = (not (List.mem n scope)) || param n in
  match e.kind with
  | Call { func = { kind = Var g; _ } as func; args }
    when g = f && (not (List.mem f scope))
         && List.length args = List.length l.params
         && List.for_all same (free l.body) ->
      let args = List.map (go scope) args in
      let bs, body = called (retyped (types_of ~result:e func typed l args)) l args in
      let_ bs body
  | Let { bindings; body; how } ->
      let scope, bindings =
        List.fold_left
          (fun (scope, bs) ((b : binding), v) ->
            let inner = b.name :: scope in
            (inner, bs @ [ (b, go (if how = Recursive then inner else scope) v) ]))
          (scope, []) bindings
      in
      { e with kind = Let { bindings; body = go scope body; how } }
  | Fn l' ->
      let scope = List.map (fun (b : binding) -> b.name) l'.params @ scope in
      { e with kind = Fn { l' with body = go scope l'.body } }
  | Match { scrutinee; clauses } ->
      let clauses = List.map (fun (q, b) -> (q, go (names q @ scope) b)) clauses in
      { e with kind = Match { scrutinee = go scope scrutinee; clauses } }
  | Par_let _ | Quasi _ | Task_of _ | Await _ | Run _ | Update _ | Change _ | Send _ -> e
  | _ -> map_children (go scope) e

let rec calls_of f (e : expr) =
  (match e.kind with Call { func = { kind = Var g; _ }; _ } when g = f -> 1 | _ -> 0)
  + List.fold_left (fun n c -> n + calls_of f c) 0 (Ast.children e)

(* A local function that does not call itself, of at most 30 nodes and making
   no function, or called from one place, is written out where it is called, as
   a small top-level one is: OCaml writes out no function that defines one, so
   the one holding it boxed the Floats it took and gave, and the maps it gives
   back can be variables. *)
let rec locals_written (e : expr) =
  let e = map_children locals_written e in
  match e.kind with
  | Let { bindings = [ (b, ({ kind = Fn l; typed = Type _; _ } as fn)) ]; body; how }
    when how = Recursive && (not (mentions b.name l.body)) && plain l.body
         && ((size l.body <= 30 && not (makes_fn l.body)) || calls_of b.name body = 1) ->
      let body = local_calls b.name fn.typed l [] body in
      if mentions b.name body then
        { e with kind = Let { bindings = [ (b, fn) ]; body; how } }
      else body
  | _ -> e

(* The functions small enough to write out where they are called: those that
   run no loop, of at most 30 nodes and calling none that does; those that call
   only natives and functions such as these, of at most 60 with those written
   out in them, as each call's numbers then get ranges of their own; and one
   called from one place that gives back a map, of at most 90. [eligible]
   tells the names a printer may write out. *)
let small_functions entries ~eligible =
  changing := changed entries;
  let calls, _ = uses entries
  and small = Hashtbl.create 16
  and loops = Hashtbl.create 16
  and functions = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; _ }; _ } ->
          Hashtbl.replace functions n ();
          if mentions n l.body then Hashtbl.replace loops n ()
      | _ -> ())
    entries;
  let fits n (l : lambda) =
    eligible n && plain l.body
    && (not (Ast.acts ~always:true l.body))
    && not (Hashtbl.mem loops n)
  in
  (* Each such function's size once those it calls are written out in it; not
     one that takes or gives Floats, which each call's ranges do little for:
     written out, small vector functions only made the code longer. *)
  let rec floats (t : Types.t) =
    match t with
    | Con ("Float", _) -> true
    | Con (_, ts) -> List.exists floats ts
    | Fun (ps, r, _) -> List.exists floats (r :: ps)
    | Record r -> floats r
    | Row_extend (_, t, r) -> floats t || floats r
    | _ -> false
  in
  let leaves = Hashtbl.create 16 in
  let rec grow () =
    let before = Hashtbl.length leaves in
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name = { name = n; _ }; value = { kind = Fn l; typed; _ }; _ }
          when fits n l && not (Hashtbl.mem leaves n) ->
            let calls = List.filter (Hashtbl.mem functions) (free l.body) in
            let of_floats = match typed with Type t -> floats t | _ -> false in
            if List.for_all (Hashtbl.mem leaves) calls && (calls = [] || not of_floats)
            then
              let written =
                List.fold_left (fun s f -> s + Hashtbl.find leaves f) (size l.body) calls
              in
              if written <= 60 then Hashtbl.replace leaves n written
        | _ -> ())
      entries;
    if Hashtbl.length leaves > before then grow ()
  in
  grow ();
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; typed; _ }; _ }
        when fits n l ->
          let size = size l.body in
          if
            (size <= 30 && not (List.exists (Hashtbl.mem loops) (free l.body)))
            || Hashtbl.mem leaves n
            || size <= 90
               && Hashtbl.find_opt calls n = Some 1
               && record_keys (exits "" l.body) <> None
          then Hashtbl.replace small n (typed, l)
      | _ -> ())
    entries;
  small

let is_var x (a : expr) = match a.kind with Var n -> n = x | _ -> false

(* The position of the one argument [ok] holds for, if exactly one does. *)
let only_one ok args =
  match List.filter (fun (_, a) -> ok a) (List.mapi (fun j a -> (j, a)) args) with
  | [ (j, _) ] -> Some j
  | _ -> None

let without j xs = List.filteri (fun k _ -> k <> j) xs

(* Whether the function [fns] gives [f] only calls its parameter [i], or passes
   it on as such a parameter of itself or another; [seen]: those taken to. *)
let rec passes fns seen (f, i) =
  List.mem (f, i) seen
  ||
  match Hashtbl.find_opt fns f with
  | Some { kind = Fn l; _ } when i < List.length l.params ->
      let x = (List.nth l.params i).name in
      let is_x = is_var x in
      let rec only (e : expr) =
        match e.kind with
        | Var n -> n <> x
        | Call { func = { kind = Var n; _ }; args } when n = x -> List.for_all only args
        | Call { func = { kind = Var h; _ }; args } when List.exists is_x args -> (
            match only_one is_x args with
            | Some j ->
                (not (rebinds h l.body))
                && passes fns ((f, i) :: seen) (h, j)
                && List.for_all (fun a -> is_x a || only a) args
            | None -> false)
        | _ -> List.for_all only (Ast.children e)
      in
      (not (rebinds x l.body)) && only l.body
  | _ -> false

(* A call that gives a function written in place to a function that only calls
   it or passes it on calls a copy of that function instead: the copy has the
   function's body where it was called, and the local names it uses as
   parameters at the end. A function it was passed on to is copied in turn, so
   OCaml calls no closure and a map the body gives back can be its fields. The
   copies come before the form that calls them. *)
let written_in ~eligible entries =
  let fns = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; _ } as fn; _ }
        when eligible n && plain l.body ->
          Hashtbl.replace fns n fn
      | _ -> ())
    entries;
  let lambda (e : expr) = match e.kind with Fn l -> l | _ -> assert false in
  let calls, _ = uses entries in
  (* A function nothing else calls, which the one written in place calls as
     #(f ...) does, is written out in the copy too: a map it gives back can be
     a loop's fields. *)
  let whole (e : expr) =
    match e.kind with
    | Call { func = { kind = Var h; _ } as hf; args }
      when Hashtbl.find_opt calls h = Some 1
           && Hashtbl.mem fns h
           && not (mentions h (lambda (Hashtbl.find fns h)).body) ->
        let fn = Hashtbl.find fns h in
        let ty = retyped (types_of ~result:e hf fn.typed (lambda fn) args) in
        let bs, body = called ty (lambda fn) args in
        let_ bs body
    | _ -> e
  in
  let call (e : expr) (func : expr) n args =
    { e with kind = Call { func = { func with kind = Var n; typed = Untyped }; args } }
  in
  let at form defs =
    (* The call [e] to [g] with [fn] at [i]: the local names fn uses are the
       copies' last parameters, under names of their own. *)
    let written (e : expr) g gf args i (fn : expr) =
      let lam = lambda fn in
      let extra = List.filter (fun n -> rebinds n form) (free fn) in
      let names = List.map made_name extra in
      let env =
        List.map2 (fun n m -> (n, fun (u : expr) -> { u with kind = Var m })) extra names
      in
      let vars ns =
        List.map2
          (fun n m ->
            let typed =
              Option.fold (find_var n lam.body) ~none:Untyped ~some:(fun t -> Type t)
            in
            { e with kind = Var m; typed })
          extra ns
      in
      let made = ref [] in
      let rec copy (use : expr) (f, i) =
        match List.assoc_opt (f, i) !made with
        | Some n -> n
        | None ->
            let fn = Hashtbl.find fns f and name = made_name f in
            made := ((f, i), name) :: !made;
            let func, args =
              match use.kind with Call c -> (c.func, c.args) | _ -> assert false
            in
            let ty = retyped (types_of ~result:use func fn.typed (lambda fn) args) in
            let c = renamed ty [] fn in
            let cl = lambda c in
            let x = (List.nth cl.params i).name in
            let rec into (e : expr) =
              let e = map_children into e in
              match e.kind with
              | Call { func = { kind = Var n; _ }; args } when n = x ->
                  let bs, body = called ~env Fun.id lam args in
                  let_ bs (whole body)
              | Call { func = { kind = Var h; _ } as hf; args } -> (
                  match only_one (is_var x) args with
                  | Some j -> call e hf (copy e (h, j)) (without j args @ vars names)
                  | None -> e)
              | _ -> e
            in
            let params = without i cl.params @ List.map (binding_of use) names in
            let value =
              let body = into cl.body in
              { c with kind = Fn { cl with params; body }; typed = Untyped }
            in
            defs := !defs @ [ Def { name = binding_of use name; doc = None; value } ];
            name
      in
      call e gf (copy e (g, i)) (without i args @ vars extra)
    in
    let rec go (e : expr) =
      let e = map_children go e in
      match e.kind with
      | Call { func = { kind = Var g; _ } as gf; args }
        when Hashtbl.mem fns g && not (rebinds g form) -> (
          let is_fn (a : expr) = match a.kind with Fn _ -> true | _ -> false in
          (* A copy is typed throughout only where the call's types are known. *)
          let known (a : expr) =
            match a.typed with Type t -> not (has_var t) | _ -> true
          in
          match List.find_index is_fn args with
          | Some i when passes fns [] (g, i) && List.for_all known (e :: args) ->
              written e g gf args i (List.nth args i)
          | _ -> e)
      | _ -> e
    in
    go
  in
  List.concat_map
    (fun (top, outcome, shown) ->
      let defs = ref [] in
      let top =
        match top with
        | Def { value = { typed = Generic _; _ }; _ } -> top
        | Def d -> Def { d with value = at d.value defs d.value }
        | Expr e -> Expr (at e defs e)
        | _ -> top
      in
      List.map (fun d -> (d, outcome, false)) !defs @ [ (top, outcome, shown) ])
    entries
