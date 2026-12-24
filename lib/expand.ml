(* Macro expansion, before analysis, so a macro's output is type-checked like
   hand-written code. Macros are Vastra functions (macro); [macro name]
   finds the one a name refers to. *)

open Reader

(* Forms holding types or quoted data rather than code, left as written. *)
let declarations = [ "type"; "enum"; "native"; "ocaml"; "quote"; "::" ]
let limit = 10_000

let rec expand ~macro (node : node) : node =
  let count = ref 0 in
  let rec outer (node : node) =
    match node.form with
    | List (({ form = Symbol name; _ } as head) :: _ as items) -> (
        match macro head with
        | Some run ->
            incr count;
            if !count > limit then
              Diagnostic.fail
                (Diagnostic.make ~why:"quasiquote" Syntax node.span
                   (Printf.sprintf "the expansion of `%s` never stops" name));
            outer (run items node.span)
        | None -> node)
    | _ -> node
  in
  let node = outer node in
  let each = Util.map_in_order (expand ~macro) in
  match node.form with
  | List ({ form = Symbol head; _ } :: _) when List.mem head declarations -> node
  | List [ ({ form = Symbol "quasiquote"; _ } as q); template ] ->
      { node with form = List [ q; holes ~macro template ] }
  | List items -> { node with form = List (each items) }
  | Vector items -> { node with form = Vector (each items) }
  | Map entries ->
      let entry (k, v) =
        let k = expand ~macro k in
        (k, expand ~macro v)
      in
      { node with form = Map (Util.map_in_order entry entries) }
  | _ -> node

(* Inside a quasiquote, only the code in ~ and ~@ holes is expanded. *)
and holes ~macro (node : node) =
  match node.form with
  | List [ ({ form = Symbol ("unquote" | "unquote-splicing"); _ } as u); e ] ->
      { node with form = List [ u; expand ~macro e ] }
  | List items -> { node with form = List (List.map (holes ~macro) items) }
  | Vector items -> { node with form = Vector (List.map (holes ~macro) items) }
  | Map entries ->
      {
        node with
        form = Map (List.map (fun (k, v) -> (holes ~macro k, holes ~macro v)) entries);
      }
  | _ -> node

let inside f (node : node) =
  match node.form with
  | List items -> { node with form = List (List.map f items) }
  | Vector items -> { node with form = Vector (List.map f items) }
  | Map entries ->
      { node with form = Map (List.map (fun (k, v) -> (f k, f v)) entries) }
  | _ -> node

(* [node], expanded, with [f] on each of its names, and whether it is in a type. A form
   quoted in a macro has its names marked as [here]'s instead, for the macro that gives
   them to say which use of it does. *)
let rec names ?(typed = false) ~here f (node : node) =
  let go = names ~typed ~here f in
  match node.form with
  | Symbol _ -> f ~typed node
  | List [ ({ form = Symbol ("quote" | "quasiquote"); _ } as q); template ] ->
      { node with form = List [ q; marked ~here f template ] }
  | List [ ({ form = Symbol "::"; _ } as colons); name; written ] ->
      { node with form = List [ colons; go name; names ~typed:true ~here f written ] }
  | List (({ form = Symbol head; _ } as h) :: rest) when List.mem head declarations ->
      { node with form = List (h :: List.map (names ~typed:true ~here f) rest) }
  | _ -> inside go node

and marked ~here f (node : node) =
  match node.form with
  | List [ ({ form = Symbol ("unquote" | "unquote-splicing"); _ } as u); e ] ->
      { node with form = List [ u; names ~here f e ] }
  | _ ->
      let mark = Option.value node.mark ~default:{ module_ = here; use = 0 } in
      { (inside (marked ~here f) node) with mark = Some mark }

(* The names that the `s in [node] use; the ones they may give to the code around them,
   after a let, a fn or an on, and in a vector, alone or in a constructor; and the ones
   outside them. *)
let written ~is_upper (node : node) =
  let given = ref [] and used = ref [] and around = ref [] in
  let rec outside (n : node) =
    match n.form with
    | List [ { form = Symbol "quasiquote"; _ }; template ] -> go ~gives:true template
    | Symbol x -> around := x :: !around
    | List items | Vector items -> List.iter outside items
    | Map entries -> List.iter (fun (_, v) -> outside v) entries
    | _ -> ()
  and go ~gives (n : node) =
    match n.form with
    | Symbol x -> if gives then given := x :: !given else used := n :: !used
    | List [ { form = Symbol ("unquote" | "unquote-splicing"); _ }; e ] -> outside e
    | List [ { form = Symbol "::"; _ }; n; _ ] -> go ~gives n
    | List ({ form = Symbol head; _ } :: _) when List.mem head declarations -> ()
    | List ({ form = Symbol ("let" | "fn" | "on"); _ } :: named :: rest) ->
        go ~gives:true named;
        List.iter (go ~gives:false) rest
    | List (({ form = Symbol c; _ } as head) :: rest) when is_upper c ->
        go ~gives:false head;
        List.iter (go ~gives) rest
    | List items -> List.iter (go ~gives:false) items
    | Vector items -> List.iter (go ~gives:true) items
    | Map entries -> List.iter (fun (_, v) -> go ~gives v) entries
    | _ -> ()
  in
  outside node;
  (!given, List.rev !used, !around)

(* Which of its arguments a macro's `s change, by their place: those they hand to a set!,
   an update! or a macro that changes them, as [changes] says of each name. *)
let changes_of ~changes (macro : node) =
  match macro.form with
  | List (_ :: _ :: { form = Vector params; _ } :: body) ->
      let place (arg : node) =
        match arg.form with
        | List [ { form = Symbol "unquote"; _ }; { form = Symbol x; _ } ] ->
            List.find_index (fun (p : node) -> p.form = Symbol x) params
        | _ -> None
      in
      let rec go (n : node) =
        match n.form with
        | List ({ form = Symbol head; _ } :: args) ->
            let changed = List.filter_map (List.nth_opt args) (changes head) in
            List.filter_map place changed @ List.concat_map go args
        | List items | Vector items -> List.concat_map go items
        | Map entries -> List.concat_map (fun (_, v) -> go v) entries
        | _ -> []
      in
      List.sort_uniq compare (List.concat_map go body)
  | _ -> []
