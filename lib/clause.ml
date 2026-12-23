(* A clause of a match on types, as code run once its type is known to take the
   value: a test of what the pattern holds besides types, and its names. *)

open Ast

let at (p : pattern) = fresh p.pat_span

(* [p] without its names, or with nothing else but them, and with a name in place
   of each map in it: the code reads its keys. *)
let rec split ~names p =
  let each ps =
    let ps, maps = List.split (List.map (split ~names) ps) in
    (ps, List.concat maps)
  in
  match p.pat with
  | PMap _ ->
      let n = Printf.sprintf "#part%d" p.pat_span.start in
      ({ p with pat = PVar n; written = None }, [ (n, p) ])
  | PCtor (c, ps) ->
      let ps, maps = each ps in
      ({ p with pat = PCtor (c, ps) }, maps)
  | PVector ps ->
      let ps, maps = each ps in
      ({ p with pat = PVector ps }, maps)
  | PVar _ when not names -> ({ p with pat = PWild; written = None }, [])
  | (PInt _ | PFloat _ | PStr _ | PBool _) when names ->
      ({ p with pat = PWild; written = None }, [])
  | _ -> (p, [])

let key value (k, p) = ((fun () -> at p (Get { key = k; record = value () })), p)
let part (n, p) = ((fun () -> at p (Var n)), p)

(* Whether [value] is one [p] matches, unless it always is: [sure]. *)
let rec test sure (value, p) =
  let both a b =
    let kind = If { condition = a; then_branch = b; else_branch = at p (Bool false) } in
    { (at p kind) with origin = Some "and" }
  in
  let all parts =
    match List.filter_map (test sure) parts with
    | [] -> None
    | t :: ts -> Some (List.fold_left both t ts)
  in
  match p.pat with
  | _ when sure p -> None
  | PMap { parts; _ } -> all (List.map (key value) parts)
  | _ ->
      let p', maps = split ~names:false p in
      let yes = Option.value (all (List.map part maps)) ~default:(at p (Bool true)) in
      let no = ({ p with pat = PWild; written = None }, at p (Bool false)) in
      let clauses = if sure p' then [ (p', yes) ] else [ (p', yes); no ] in
      Some (at p (Match { scrutinee = value (); clauses }))

(* [body] with the names [p] gives parts of [value]. *)
let rec bind (value, p) body =
  match p.pat with
  | _ when Ast.names p = [] -> body
  | PVar name ->
      let b = { name; name_span = p.pat_span; written = p.written } in
      fresh body.span (Let { bindings = [ (b, value ()) ]; body; how = Names })
  | PMap { parts; _ } -> List.fold_right bind (List.map (key value) parts) body
  | _ ->
      let p, maps = split ~names:true p in
      let body = List.fold_right bind (List.map part maps) body in
      let kind = Match { scrutinee = value (); clauses = [ (p, body) ] } in
      { (fresh body.span kind) with origin = Some "clause" }

(* The clause for the value named [n]: its test, and its body. *)
let code sure n p body =
  let value = part (n, p) in
  let body = if p.pat = PVar n then body else bind value body in
  match test sure value with
  | None -> body
  | Some condition ->
      let else_branch = fresh body.span Pass in
      fresh body.span (If { condition; then_branch = body; else_branch })
