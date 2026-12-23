(* A program's own natives (`ocaml` declarations): an OCaml value it names and
   the Vastra type it is given. A native build calls it directly, so OCaml's
   compiler checks the type as it builds; the interpreter compiles the same
   call into a plugin and loads it ([load], which the vastra command sets). *)

let p = Printf.sprintf

(* What crosses: numbers, text, truth, nothing, and vectors of them. *)
type kind = Float | Int | Str | Bool | Unit | Vector of kind

let rec kind (n : Reader.node) =
  match n.form with
  | Symbol "Float" -> Some Float
  | Symbol "Int" -> Some Int
  | Symbol "String" -> Some Str
  | Symbol "Bool" -> Some Bool
  | Symbol "Unit" -> Some Unit
  | Vector [ x ] -> Option.map (fun k -> Vector k) (kind x)
  | _ -> None

(* A function's parameters and result, or a value's kind with no parameters,
   or None for a type that cannot cross. *)
let signature (n : Reader.node) =
  match n.form with
  | List ({ form = Symbol "Fn"; _ } :: (_ :: _ as rest)) -> (
      let ks = List.map kind rest in
      if List.mem None ks then None
      else
        match List.rev (List.map Option.get ks) with
        | r :: ps -> Some (List.rev ps, r, true)
        | [] -> None)
  | _ -> Option.map (fun k -> ([], k, false)) (kind n)

(* [code], a Value.t, as OCaml holds a [k]; and back. *)
let rec to_ocaml k code =
  match k with
  | Float -> p "(Rt.float %s)" code
  | Int -> p "(Rt.ocaml_int %s)" code
  | Str -> p "(Rt.str %s)" code
  | Bool -> p "(Rt.truth %s)" code
  | Unit -> p "(ignore %s)" code
  | Vector k -> p "(Array.map (fun x -> %s) (Rt.items %s))" (to_ocaml k "x") code

let rec of_ocaml k code =
  match k with
  | Float -> p "(Value.Float %s)" code
  | Int -> p "(Value.Int (Z.of_int %s))" code
  | Str -> p "(Value.Str %s)" code
  | Bool -> p "(Value.Bool %s)" code
  | Unit -> p "(let () = %s in Value.Unit)" code
  | Vector k -> p "(Value.Vector (Array.map (fun x -> %s) %s))" (of_ocaml k "x") code

(* The value, as a Value.t: a function a call of which calls [path], an
   exception it raises stopping the program with what it says. *)
let value name path (ps, r, fn) =
  if not fn then of_ocaml r path
  else
    let args = List.mapi (fun i _ -> p "a%d" i) ps in
    let call =
      p "((%s) %s)" path
        (if ps = [] then "()" else String.concat " " (List.map2 to_ocaml ps args))
    in
    p
      "(Value.Builtin { builtin_name = %S; run = (function [ %s ] -> %s | _ -> raise \
       (Value.Internal \"wrong number of arguments\")) })"
      name (String.concat "; " args)
      (of_ocaml r (p "(try %s with e -> Rt.ocaml_raised %S e)" call path))

(* What a plugin gives: its value, which [load] takes. *)
let loaded : Value.t option ref = ref None

let load :
    (name:Ast.binding -> path:string -> packages:string list -> Reader.node -> Value.t)
    ref =
  ref (fun ~name ~path:_ ~packages:_ _ ->
      Diagnostic.fail
        (Diagnostic.make Name name.Ast.name_span
           "an OCaml call runs only in a native build here"))
