(* @: each (await x) is pulled out of the expression around it, in
   evaluation order, into a chain of tasks, up to its boundary: a function's
   body, a branch of an if or a match clause, or else the top-level form.
   (:count @model) becomes
   (task/and-then <the task for model> (fn [@1] (task/succeed (:count @1)))).
   What is written before an @ and could differ after its wait is worked out before
   it, as (task/succeed total) in the chain. *)

open Ast

let count = ref 0

(* "@1" cannot clash with a name in the program: the reader reads @ as await. *)
let fresh () =
  incr count;
  "@" ^ string_of_int !count

(* Nodes made here say they come from @, so errors in them name it. *)
let at (e : expr) kind = Ast.fresh ~origin:"@" e.span kind
let var e name = at e (Var name)
let call e f args = at e (Call { func = var e f; args })
let succeed e = call e "task/succeed" [ e ]

let chain binds tail =
  List.fold_right
    (fun (name, task) rest ->
      call task "task/and-then"
        [
          task;
          at task (Fn { params = [ name_at name task.span ]; gives = None; body = rest });
        ])
    binds tail

(* A function that waits gives a task, and each run of the task runs all of its
   body, the lines before the first @ too. *)
let delayed (task : expr) =
  let body = Fn { params = [ name_at "@" task.span ]; gives = None; body = task } in
  call task "task/and-then" [ succeed (var task "unit"); at task body ]

(* What the file knows of the names in the form being lifted: whether one's value may
   change, for a function of the library, which arguments it may call, and whether one
   is a constructor. *)
type known = {
  changes : string -> bool;
  calls : string -> bool list option;
  makes : string -> bool;
}

let known =
  ref { changes = Fun.const false; calls = Fun.const None; makes = Fun.const false }

(* Where the name that a set! or an update! changes is written: it is a place, not read
   before what it is given. *)
let place = ref Diagnostic.nowhere

(* Whether [e] gives the same after a wait as before it, and does nothing. *)
let rec steady (e : expr) =
  match e.kind with
  | Var n -> e.span = !place || not (!known.changes n)
  | Fn _ -> true
  | Call { func = { kind = Var f; _ }; args } -> (
      match !known.calls f with
      | Some calls when List.compare_lengths calls args = 0 ->
          List.for_all2 (fun c -> if c then steady_call else steady) calls args
      | _ -> false)
  | Call _ | Send _ | Change _ -> false
  | _ -> List.for_all steady (children e)

(* Whether each call of the function [e] does. *)
and steady_call (e : expr) =
  match e.kind with
  | Var f -> Option.is_some (!known.calls f)
  | Fn l -> steady l.body
  | Keyword _ -> true
  | _ -> false

(* [e], worked out before what waits after it. A map or a vector written there keeps
   its place, where its type may be told: each of its parts is. *)
let rec before (e : expr) =
  let parts es rebuild =
    let results = List.map before es in
    (List.concat_map fst results, { e with kind = rebuild (List.map snd results) })
  in
  match e.kind with
  | _ when steady e -> ([], e)
  | Vector items -> parts items (fun items -> Vector items)
  | Record fields ->
      let keys, values = List.split fields in
      parts values (fun values -> Record (List.combine keys values))
  | Call { func = { kind = Var c; _ } as func; args } when !known.makes c ->
      parts args (fun args -> Call { func; args })
  | _ ->
      let name = fresh () in
      ([ (name, succeed e) ], var e name)

(* The tasks and the values of parts worked out from left to right. *)
let in_order results =
  let part (binds, e) (rest, es) =
    let held, e = if rest = [] then ([], e) else before e in
    (binds @ held @ rest, e :: es)
  in
  List.fold_right part results ([], [])

(* [e] with its awaits replaced by names, and the tasks giving those names, in
   the order they run. *)
let rec anf (e : expr) =
  let rebuild kind = { e with kind } in
  match e.kind with
  | Pass -> ([], e)
  | Await x ->
      let binds, x = anf x in
      let name = fresh () in
      (binds @ [ (name, at e (Task_of x)) ], var e name)
  | Int _ | Hex _ | Float _ | Bool _ | Str _ | Var _ | Keyword _ | Quote _ | Quasi _ | Task_of _
  | Run _ | Copy _ ->
      ([], e)
  | Vector items ->
      let binds, items = each items in
      (binds, rebuild (Vector items))
  | Record fields ->
      let binds, values = each (List.map snd fields) in
      (binds, rebuild (Record (List.combine (List.map fst fields) values)))
  | Get g ->
      let binds, record = anf g.record in
      (binds, rebuild (Get { g with record }))
  | Read { target; path } ->
      let binds, target, path, _ = along target path [] in
      (binds, rebuild (Read { target; path }))
  | Set { target; path; value } ->
      let binds, target, path, last = along target path [ value ] in
      (binds, rebuild (Set { target; path; value = List.hd last }))
  | Update { target; path; func } ->
      let binds, target, path, last = along target path [ func ] in
      (binds, rebuild (Update { target; path; func = List.hd last }))
  | Change { target; value } ->
      let outer = !place in
      place := target.span;
      let binds, value = anf value in
      place := outer;
      (binds, rebuild (Change { target; value }))
  | Send x ->
      let binds, x = anf x in
      (binds, rebuild (Send x))
  | Call { func; args } ->
      let binds, parts = each (func :: args) in
      (binds, rebuild (Call { func = List.hd parts; args = List.tl parts }))
  | Fn l ->
      let body, task = lifted l.body in
      ([], rebuild (Fn { l with body = (if task then delayed body else body) }))
  (* Branches are boundaries: if one awaits, the others become tasks too, and
     the if, match or platform is a task, awaited where it is. *)
  | If { condition; then_branch; else_branch } ->
      let binds, condition = anf condition in
      let t = lifted then_branch in
      let f = lifted else_branch in
      let task = snd t || snd f in
      awaited e binds task
        (If { condition; then_branch = branch task t; else_branch = branch task f })
  | Match { scrutinee; clauses } ->
      let binds, scrutinee = anf scrutinee in
      let bodies = Util.map_in_order (fun (_, body) -> lifted (lines body)) clauses in
      let task = List.exists snd bodies in
      let clause (p, body) b = (p, with_lines body (branch task b)) in
      awaited e binds task (Match { scrutinee; clauses = List.map2 clause clauses bodies })
  | Platform p ->
      let native = lifted p.native in
      let js = lifted p.js in
      let task = snd native || snd js in
      let native = branch task native and js = branch task js in
      awaited e [] task (Platform { p with native; js })
  | Let { bindings; body; how } -> let_ e how bindings body
  | Par_let { bindings; body } ->
      let value (b, v) =
        match anf v with
        | [], v -> (b, v)
        | (_, waits) :: _, _ ->
            Diagnostic.fail
              (Diagnostic.make ~why:"parallel" Syntax waits.span
                 "a binding of par/let cannot wait for a task: the bindings run together"
              |> Diagnostic.note "wait for it in a let around the par/let")
      in
      let bindings = Util.map_in_order value bindings in
      let body, task = lifted body in
      awaited e [] task (Par_let { bindings; body })

and each es = in_order (Util.map_in_order anf es)

(* The value a path starts from, the path and what comes after it. *)
and along target path last =
  let at = List.filter_map (function At x -> Some x | Key _ -> None) path in
  let binds, parts = each ((target :: at) @ last) in
  let step parts step =
    match (step, parts) with
    | At _, x :: parts -> (parts, At x)
    | step, parts -> (parts, step)
  in
  let last, path = List.fold_left_map step (List.tl parts) path in
  (binds, List.hd parts, path, last)

(* [e] as it runs: unchanged if it awaits nothing, else a task giving its value. *)
and lifted e =
  match anf e with
  | [], e -> (e, false)
  | [ (name, task) ], { kind = Var v; _ } when v = name -> (task, true)
  | binds, value -> (chain binds (succeed value), true)

and branch task (body, awaits) = if task && not awaits then succeed body else body

and awaited e binds task kind =
  if task then
    let name = fresh () in
    (binds @ [ (name, { e with kind }) ], var e name)
  else (binds, { e with kind })

(* A binding's awaits run after the bindings before it, which they may use. *)
and let_ e how bindings body =
  let rec split before = function
    | [] -> (List.rev before, None)
    | (b, v) :: rest -> (
        match anf v with
        | [], v -> split ((b, v) :: before) rest
        | binds, v -> (List.rev before, Some (binds, (b, v) :: rest)))
  in
  let keep before inner =
    if before = [] then inner
    else { e with kind = Let { bindings = before; body = inner; how } }
  in
  match split [] bindings with
  | before, None -> (
      match lifted body with
      | body, false -> ([], { e with kind = Let { bindings = before; body; how } })
      | body, true ->
          let name = fresh () in
          ([ (name, keep before body) ], var e name))
  | before, Some (binds, rest) ->
      let inner, task = lifted { e with kind = Let { bindings = rest; body; how } } in
      let inner = if task then inner else succeed inner in
      let name = fresh () in
      ([ (name, keep before (chain binds inner)) ], var e name)

(* At the top level a definition's tasks run when it is defined, and an
   expression's when it is reached (Run). *)
(* The first @ in [e] that isn't inside a function value. *)
let rec first_await (e : expr) =
  match e.kind with
  | Await _ -> Some e
  | Fn _ -> None
  | _ -> List.find_map first_await (children e)

let top it (top : top) =
  known := it;
  match top with
  | Def d -> (
      match lifted d.value with
      | value, false -> Def { d with value }
      | task, true -> Def { d with value = at task (Run task) })
  (* Only @ runs a task: one written without it is a value. *)
  | Expr e -> (
      match lifted e with
      | e, false -> Expr e
      | task, true -> Expr (at task (Run task)))
  | On o -> On { o with handler = fst (lifted o.handler) }
  (* A view only reads: it runs after every change. *)
  | View ({ place; draw = { kind = Fn l; _ }; _ } as v) -> (
      let refuse (at : expr) message =
        Diagnostic.fail (Diagnostic.make ~why:"views" Syntax at.span message)
      in
      Option.iter
        (fun at -> refuse at "a view's place is a selector or a window, which needs no @")
        (first_await place);
      match first_await l.body with
      | Some at ->
          Diagnostic.fail
            (Diagnostic.make ~why:"views" Syntax at.span "a view cannot wait"
            |> Diagnostic.note
                 "it is drawn after every change, and a wait would hold up the drawing")
      | None -> View v)
  | top -> top
