type span = Reader.span

(* Only set! and update! end in one. *)
let bang name = String.ends_with ~suffix:"!" name
let unbang name = String.sub name 0 (String.length name - 1)

(* [written]: the type written on a name, name::Type, as the checker reads it. *)
type binding = { name : string; name_span : span; written : Reader.node option }

let name_at name name_span = { name; name_span; written = None }

(* A let's name is a pattern when the let has failure clauses. [written]: the type
   written on a name, or the pattern itself where it may be one, as String is.
   [takes]: in a match on types, the type of the value matched, and of those a
   clause takes. [made]: whether a macro wrote it, or the clause it starts. *)
type pattern = {
  pat : pat;
  pat_span : span;
  written : Reader.node option;
  made : bool;
  mutable takes : (Types.t * Types.t) option;
}

and pat =
  | PWild
  | PVar of string
  | PInt of Z.t
  | PFloat of float
  | PStr of string
  | PBool of bool
  | PCtor of string * pattern list
  | PVector of pattern list
  (* {:name "Ana" | _}, [others] being whether it has other keys. The checker makes
     code of it (Clause), so nothing after sees one. *)
  | PMap of { parts : (string * pattern) list; others : bool }

(* [origin]: the macro this expression was expanded from, if any. [typed]: what
   the checker tells the code that runs about it. [copies]: where it copies a
   vector or a map before writing it, once the checker has worked that out;
   code it hasn't is copied at each write, as nothing says what sees it. The
   copies of it made to run share it, as a form checked later may add to it.
   [acts]: what the checker finds of a call, shared as [copies] is. *)
(* The checker selects the clauses of a with, and of a platform, and supplies Option
   fields. *)
type expr = {
  mutable kind : kind;
  mutable span : span;
  mutable origin : string option;
  mutable typed : typed;
  copies : copy list option ref;
  mutable acts : acting ref;
}

(* Whether a call may change the file's state or send a message: never, when what the
   function around it is given does, or always. *)
and acting = Never | When_given | Always

(* A copy made before a write, as the old value can still be seen: of a level
   of a set or update's path, by the steps to it; of a part, by keys, of a
   call's argument, by its place, or of what an update's function is given;
   of each element of an argument; or of a part of a name of the file's
   state, before a call, or a function made, that may change it. [Gone x], on
   a branch, is no copy: the vector x is let go as it starts, as nothing after
   reads what it holds, so a copy may be written into it. [Rerun], where the
   body of a function that waits starts, copies a part of a parameter, or all of
   it, each time the task it gives runs: the same value is there for the next
   run. Unless the call says the task runs [Once], there and then. *)
and copy =
  | Level of int
  | Arg of int * string list
  | Each of int
  | State of string * string list
  | Gone of string
  | Rerun of { name : string; keys : string list; all : bool }
  | Once

(* The types running code needs, and a printer. *)
and typed =
  | Untyped
  | Literal of num (* a whole number of this type *)
  | Use of num list * Types.t (* a name told types, used at these; and its type here *)
  | Generic of int list * Types.t (* a function told the types of these variables *)
  | In_module of string (* a native given the module where it is used *)
  | Told_type of Shape.t (* a native told the written type of what it gives *)
  | Type of Types.t (* any other expression's type, for a printer that needs it *)

(* [Hidden v]: the type an enclosing generic function is told for its variable
   v. [Other t]: a type that is no number's, which may have such variables. *)
and num = Known of Num.t | Hidden of int | Other of Types.t

and kind =
  | Int of Z.t
  | Hex of Z.t (* any whole-number type, never a Float *)
  | Float of float
  | Bool of bool
  | Str of string
  | Var of string
  | Keyword of string
  | Vector of expr list
  | Record of (string * expr) list
  | Get of { key : string; record : expr }
  | Read of { target : expr; path : step list } (* (get target step ...) *)
  | Set of { target : expr; path : step list; value : expr }
  | Update of { target : expr; path : step list; func : expr }
  | Change of { target : expr; value : expr }
    (* set! or update!: the file's name [target] gets [value] *)
  | Send of expr (* a message of the file's, handled after the current one *)
  | Copy of { value : expr; keys : string list; all : bool; rerun : bool }
      (* a copy the checker placed, written in for a printer: of the vector or
         map at [keys] and each map on the way, or with [all], of each vector
         and map in [value]; with [rerun], only if the task can run again *)
  | Fn of lambda
  | Let of { bindings : (binding * expr) list; body : expr; how : how }
  | Par_let of { bindings : (binding * expr) list; body : expr }
    (* the bindings run together: none uses another or waits for a task *)
  | If of { condition : expr; then_branch : expr; else_branch : expr }
  | Match of { scrutinee : expr; clauses : (pattern * expr) list }
  | Platform of { native : expr; js : expr; only : string option }
    (* what runs on each platform, of which the checker leaves this one's. [only]: the
       platform of the one clause written, the other's being unit *)
  | Pass (* in a clause of a match on types: the clauses after it take the value *)
  | Call of { func : expr; args : expr list }
  | Quote of Reader.node
  | Quasi of quasi
  | Await of expr (* @x, until Lift pulls it out *)
  | Task_of of expr (* after Lift: the task for x, a task *)
  | Run of expr (* after Lift, a definition's value: run the task when defining *)

(* A quasiquote template: code with holes filled when it is evaluated. *)
and quasi =
  | Leaf of Reader.node
  | Unquote of expr
  | Coll of coll * item list

(* A step of a path in get, set and update: a map's key, written as a
   keyword, or a vector's index, computed. *)
and step = Key of string * span | At of expr
and item = Item of quasi | Splice of expr
and coll = CList | CVector | CMap
(* [gives]: the type written after the parameters, of what a call gives. *)
and lambda = { params : binding list; gives : Reader.node option; body : expr }

(* How a let names: a value; a set! or update! line, changing a name and
   keeping its type; or a named fn line, a function that can call itself. *)
and how = Names | Changes | Recursive

(* An expression made from code, which the checkers haven't seen. *)
let fresh ?origin span kind =
  { kind; span; origin; typed = Untyped; copies = ref None; acts = ref Never }

(* Types and constructor fields stay as reader nodes; the checker reads them. *)
type ctor = {
  ctor_name : string;
  fields : Reader.node list;
  ctor_span : span;
  word : string option; (* what it is called outside, in data *)
}

type top =
  | Def of { name : binding; doc : string option; value : expr }
  | Expr of expr
  | Type of {
      name : binding;
      params : binding list;
      ctors : ctor list;
      shape : Reader.node option; (* the map type it names instead *)
    }
  (* [later]: it runs what it is given after the call, not in it. *)
  | Native of {
      name : binding;
      ty : Reader.node;
      later : bool;
      ocaml : (string * string list) option;
    }
    (* [ocaml]: a program's own native, the OCaml value at that path, from
       those packages *)
  | Macro of {
      name : binding;
      doc : string option;
      params : binding list;
      rest : binding option;
      body : expr;
    }
  | On of { handler : expr; shown : string; window : bool; waits : bool }
    (* a handler, as (fn [event] (match event pattern (Some (fn [] body)) _ None)):
       [shown], its pattern as written; [window], whether it takes window events;
       [waits], whether its body has an @ *)
  | View of { place : expr; draw : expr; shown : string }
    (* what is shown at [place], drawn again after every change by
       [draw], (fn [] body); [shown], the place as written *)
  | Ns of {
      name : string;
      requires : require list;
      targets : string list;
      imports : import list;
    }

and require = { module_ : string; alias : string option; refer : string list; at : span }

(* An ES module, named [local] in the module that imports it, or with no [spec] what
   the platform has by that name, as document. *)
and import = { local : string; spec : string option; import_at : span }

(* The expressions directly inside [e]. *)
let children e =
  let steps = List.filter_map (function At x -> Some x | Key _ -> None) in
  match e.kind with
  | Int _ | Hex _ | Float _ | Bool _ | Str _ | Var _ | Keyword _ | Quote _ | Pass -> []
  | Vector es -> es
  | Record fs -> List.map snd fs
  | Get { record = x; _ } | Await x | Task_of x | Run x | Send x
  | Copy { value = x; _ } ->
      [ x ]
  | Read { target; path } -> target :: steps path
  | Set { target; path; value = last } | Update { target; path; func = last } ->
      (target :: steps path) @ [ last ]
  | Change { target; value } -> [ target; value ]
  | Fn l -> [ l.body ]
  | Let { bindings; body; _ } | Par_let { bindings; body } ->
      List.map snd bindings @ [ body ]
  | If { condition; then_branch; else_branch } -> [ condition; then_branch; else_branch ]
  | Match { scrutinee; clauses } -> scrutinee :: List.map snd clauses
  | Platform { native; js; _ } -> [ native; js ]
  | Call { func; args } -> func :: args
  | Quasi q ->
      let rec holes = function
        | Unquote x -> [ x ]
        | Coll (_, items) ->
            List.concat_map (function Item q -> holes q | Splice x -> [ x ]) items
        | Leaf _ -> []
      in
      holes q

(* Whether [e] has a platform in it. *)
let rec splits e =
  match e.kind with Platform _ -> true | _ -> List.exists splits (children e)

(* Whether a clause's body may leave the value to the clauses after it. *)
let passes body =
  match body.kind with If { else_branch = { kind = Pass; _ }; _ } -> true | _ -> false

(* What a clause does once its test is met, and [body] doing [e] then. *)
let lines body =
  match body.kind with
  | If { then_branch; else_branch = { kind = Pass; _ }; _ } -> then_branch
  | _ -> body

let with_lines body e =
  match body.kind with
  | If ({ else_branch = { kind = Pass; _ }; _ } as i) ->
      { body with kind = If { i with then_branch = e } }
  | _ -> e

(* Whether an if was written with no else, whose unit spans the whole if, or a cond, the
   ifs it stands for, with no last [_ ...]. A task may give that unit (Lift). *)
let rec no_else e =
  match e.kind with
  | If { else_branch = { span; kind; _ } as other; _ } when span = e.span -> (
      match kind with
      | Var "unit" | Call { args = [ { kind = Var "unit"; _ } ]; _ } -> true
      | _ -> e.origin = Some "cond" && no_else other)
  | _ -> false

(* What gives [e]'s value: a body's last form, after its lines. *)
let rec value_of e =
  match e.kind with Let { body; _ } | Par_let { body; _ } -> value_of body | _ -> e

(* Whether [e] waits, or may change something, as it runs: with a set!, a send or a
   call that acts, or [always], one that does whatever the function around is given. *)
let rec acts ?(always = false) e =
  match e.kind with
  | Run _ | Await _ | Send _ | Change _ -> true
  | Call _ when !(e.acts) = Always || ((not always) && !(e.acts) = When_given) -> true
  | Fn _ -> false
  | _ -> List.exists (acts ~always) (children e)

(* The names a pattern gives. *)
let rec names p =
  match p.pat with
  | PVar n -> [ n ]
  | PCtor (_, ps) | PVector ps -> List.concat_map names ps
  | PMap { parts; _ } -> List.concat_map (fun (_, p) -> names p) parts
  | _ -> []

(* What a line works out before an @ that comes after it, the name Lift gives it, and
   the rest of the line. *)
let held e =
  match e.kind with
  | Call { func = { kind = Var "task/and-then"; _ }; args = [ made; { kind = Fn l; _ } ] }
    when made.origin = Some "@" -> (
      match (made.kind, l.params) with
      | Call { func = { kind = Var "task/succeed"; _ }; args = [ x ] }, [ name ] ->
          Some (x, name, l.body)
      | _ -> None)
  | _ -> None

(* The body of a function that waits, which Lift keeps for when its task runs. *)
let delayed e =
  match held e with
  | Some ({ kind = Var "unit"; _ }, _, body) -> Some body
  | _ -> None

(* Whether the task [e] gives copies what it was given when it can run again. *)
let rec reruns e =
  match e.kind with
  | Copy c -> c.rerun
  | Fn _ -> false
  | _ -> List.exists reruns (children e)

(* What [e] does before it waits: the messages it sends, by their
   constructors, and the functions it calls. What a function value does,
   an @'s rest included, comes later. *)
let rec before_waiting e =
  let own =
    match e.kind with
    | Send { kind = Var c | Call { func = { kind = Var c; _ }; _ }; _ } -> [ `Sends c ]
    | Call { func = { kind = Var f; _ }; _ } -> [ `Calls f ]
    | _ -> []
  in
  match (e.kind, delayed e) with
  | _, Some body -> before_waiting body
  | Fn _, _ -> []
  | _ -> own @ List.concat_map before_waiting (children e)

(* The pattern of a handler, as Analyze builds it. *)
let handler_pattern e =
  match e.kind with
  | Fn { body = { kind = Match { clauses = (p, _) :: _; _ }; _ }; _ } -> Some p
  | _ -> None

(* The body a handler runs, after Lift. *)
let handler_body e =
  match e.kind with
  | Fn { body = { kind = Match { clauses = (_, some) :: _; _ }; _ }; _ } -> (
      match some.kind with
      | Call { args = [ { kind = Fn l; _ } ]; _ } -> Some l.body
      | _ -> None)
  | _ -> None

(* The file's names [e] changes with set! or update!. *)
let rec changes e =
  (match e.kind with Change { target = { kind = Var n; _ }; _ } -> [ n ] | _ -> [])
  @ List.concat_map changes (children e)

(* Fn and Fn! are how a function's type is written, not the name of one. *)
let is_type n =
  n <> "Fn" && n <> "Fn!"
  && (String.contains n '/' || (n <> "" && n.[0] >= 'A' && n.[0] <= 'Z'))

(* A global name used: where, by code of which macro, and in which platform's clause. *)
type use = { used : string; at : span; by : string option; clause : string option }

(* The types a type as written names. *)
let rec type_uses (node : Reader.node) =
  match node.form with
  | Symbol used when is_type used ->
      [ { used; at = node.span; by = node.origin; clause = None } ]
  | List items | Vector items -> List.concat_map type_uses items
  | Map entries -> List.concat_map (fun (_, v) -> type_uses v) entries
  | _ -> []

let type_names node = List.map (fun u -> u.used) (type_uses node)

(* The global names an expression uses, those not bound inside it: the first use of
   each in each platform's clause. *)
let uses e =
  let found = Hashtbl.create 16 and clause = ref None in
  let note u =
    if not (Hashtbl.mem found (u.used, !clause)) then
      Hashtbl.add found (u.used, !clause) { u with clause = !clause }
  in
  (* So are the types written on its names: code checked against a type
     is checked again when the type changes, as when a name does. *)
  let written w = Option.iter (fun w -> List.iter note (type_uses w)) w in
  (* A constructor in a pattern is a reference too: a type that gains one
     breaks the match. *)
  let rec pat_names p =
    written p.written;
    match p.pat with
    | PVar n -> [ n ]
    | PCtor (used, ps) ->
        note { used; at = p.pat_span; by = None; clause = None };
        List.concat_map pat_names ps
    | PVector ps -> List.concat_map pat_names ps
    | PMap { parts; _ } -> List.concat_map (fun (_, p) -> pat_names p) parts
    | _ -> []
  in
  let rec go bound e =
    let go' = go bound in
    match e.kind with
    | Var used ->
        if not (List.mem used bound) then
          note { used; at = e.span; by = e.origin; clause = None }
    | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ | Pass -> ()
    | Vector es -> List.iter go' es
    | Record fs -> List.iter (fun (_, v) -> go' v) fs
    | Get { record; _ }
    | Await record
    | Task_of record
    | Run record
    | Send record
    | Copy { value = record; _ } ->
        go' record
    | Read { target; path } ->
        go' target;
        List.iter (function At e -> go' e | Key _ -> ()) path
    | Set { target; path; value = last } | Update { target; path; func = last } ->
        go' target;
        List.iter (function At e -> go' e | Key _ -> ()) path;
        go' last
    | Change { target; value } ->
        go' target;
        go' value
    | Fn l ->
        List.iter (fun (b : binding) -> written b.written) l.params;
        written l.gives;
        go (List.map (fun b -> b.name) l.params @ bound) l.body
    | Let { bindings; body; how = Recursive } ->
        let bound = List.map (fun (b, _) -> b.name) bindings @ bound in
        List.iter
          (fun ((b : binding), v) ->
            written b.written;
            go bound v)
          bindings;
        go bound body
    | Let { bindings; body; _ } | Par_let { bindings; body } ->
        let bound =
          List.fold_left
            (fun bound ((b : binding), v) ->
              written b.written;
              go bound v;
              b.name :: bound)
            bound bindings
        in
        go bound body
    | If { condition; then_branch; else_branch } ->
        go' condition;
        go' then_branch;
        go' else_branch
    | Match { scrutinee; clauses } ->
        go' scrutinee;
        List.iter (fun (p, body) -> go (pat_names p @ bound) body) clauses
    | Platform { native; js; _ } ->
        let outer = !clause in
        clause := Some "native";
        go' native;
        clause := Some "js";
        go' js;
        clause := outer
    | Call { func; args } ->
        go' func;
        List.iter go' args
    | Quote _ -> ()
    | Quasi q ->
        let rec quasi = function
          | Unquote e -> go' e
          | Coll (_, items) ->
              List.iter (function Item q -> quasi q | Splice e -> go' e) items
          | Leaf _ -> ()
        in
        quasi q
  in
  go [] e;
  Hashtbl.fold (fun _ u acc -> u :: acc) found []

let references e = List.sort_uniq compare (List.map (fun u -> u.used) (uses e))

(* A type as written, with the names of its types mapped by [f]. *)
let rec rename_type f (node : Reader.node) =
  match node.form with
  | Symbol n when is_type n -> { node with form = Symbol (f n) }
  | List items -> { node with form = List (List.map (rename_type f) items) }
  | Vector items -> { node with form = Vector (List.map (rename_type f) items) }
  | Map entries ->
      { node with form = Map (List.map (fun (k, v) -> (k, rename_type f v)) entries) }
  | _ -> node

(* [e] with every global name (free variables, constructors) mapped by [f];
   names bound inside [e], or in [bound], are left alone. A call to a global is
   then given to [call], renamed, to rewrite. [unseen]: as new code, with
   nothing the checkers found out about it. *)
let rename f ?(call = Fun.id) ?(bound = []) ?(unseen = false) e =
  let written = Option.map (rename_type f) in
  let rec pat p =
    let p = if p.written = None then p else { p with written = written p.written } in
    match p.pat with
    | PCtor (c, ps) -> { p with pat = PCtor (f c, List.map pat ps) }
    | PVector ps -> { p with pat = PVector (List.map pat ps) }
    | PMap m ->
        let parts = List.map (fun (k, p) -> (k, pat p)) m.parts in
        { p with pat = PMap { m with parts } }
    | _ -> p
  in
  let binding (b : binding) =
    if b.written = None then b else { b with written = written b.written }
  in
  let rec go bound e =
    let go' = go bound in
    let steps = List.map (function At e -> At (go' e) | key -> key) in
    let kind =
      match e.kind with
      | Var n -> if List.mem n bound then e.kind else Var (f n)
      | (Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ | Quote _ | Pass) as k -> k
      | Vector es -> Vector (List.map go' es)
      | Record fs -> Record (List.map (fun (k, v) -> (k, go' v)) fs)
      | Get g -> Get { g with record = go' g.record }
      | Read r -> Read { target = go' r.target; path = steps r.path }
      | Await x -> Await (go' x)
      | Task_of x -> Task_of (go' x)
      | Run x -> Run (go' x)
      | Set s -> Set { target = go' s.target; path = steps s.path; value = go' s.value }
      | Update u ->
          Update { target = go' u.target; path = steps u.path; func = go' u.func }
      | Change c -> Change { target = go' c.target; value = go' c.value }
      | Send x -> Send (go' x)
      | Copy c -> Copy { c with value = go' c.value }
      | Fn l ->
          let body = go (List.map (fun b -> b.name) l.params @ bound) l.body in
          let gives = written l.gives in
          Fn { params = List.map binding l.params; gives; body }
      | Let l ->
          let bindings, body = let_ ~how:l.how bound l.bindings l.body in
          Let { l with bindings; body }
      | Par_let { bindings; body } ->
          let bindings, body = let_ bound bindings body in
          Par_let { bindings; body }
      | If { condition; then_branch; else_branch } ->
          If
            {
              condition = go' condition;
              then_branch = go' then_branch;
              else_branch = go' else_branch;
            }
      | Match { scrutinee; clauses } ->
          Match
            {
              scrutinee = go' scrutinee;
              clauses =
                List.map (fun (p, body) -> (pat p, go (names p @ bound) body)) clauses;
            }
      | Platform p -> Platform { p with native = go' p.native; js = go' p.js }
      | Call { func; args } -> (
          match func.kind with
          | Var n when not (List.mem n bound) ->
              (call { e with kind = Call { func = go' func; args = List.map go' args } })
                .kind
          | _ -> Call { func = go' func; args = List.map go' args })
      | Quasi q ->
          let rec quasi = function
            | Unquote x -> Unquote (go' x)
            | Coll (c, items) ->
                Coll
                  ( c,
                    List.map
                      (function Item q -> Item (quasi q) | Splice x -> Splice (go' x))
                      items )
            | q -> q
          in
          Quasi (quasi q)
    in
    if unseen then fresh ?origin:e.origin e.span kind else { e with kind }
  and let_ ?(how = Names) bound bindings body =
    let bound, bindings =
      List.fold_left
        (fun (bound, acc) (b, v) ->
          let inside = b.name :: bound in
          let v = go (if how = Recursive then inside else bound) v in
          (* A name that changes was given one before, in [e] or around it. *)
          if how = Changes && not (List.mem b.name bound) then
            (bound, ({ b with name = f b.name }, v) :: acc)
          else (inside, (binding b, v) :: acc))
        (bound, []) bindings
    in
    (List.rev bindings, go bound body)
  in
  go bound e

(* The type a function is told, or its variable; and [t] or [n] with the types
   [told] gives variables. *)
let type_told = function
  | Known t -> Types.con (Num.name t)
  | Hidden v -> Types.Var v
  | Other t -> t

let with_types told t =
  if told = [] || not (Types.has_var t) then t
  else
    Types.map_type
      (function
        | Types.Var v as t -> Option.value (List.assoc_opt v told) ~default:t | t -> t)
      t

let told_with told = function
  | Known _ as n -> n
  | n -> (
      match with_types told (type_told n) with
      | Con (c, []) when Num.is_name c -> Known (Num.of_name c)
      | Var v -> Hidden v
      | t -> Other t)
