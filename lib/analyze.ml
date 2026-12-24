(* Data → syntax tree: recognises special forms and checks their shape. *)

open Ast

let special_forms =
  [
    "fn";
    "let";
    "par/let";
    "if";
    "match";
    "cond";
    "platform";
    "type";
    "enum";
    "native";
    "ocaml";
    "get";
    "set";
    "update";
    "macro";
    "do";
    "later";
    "with";
    "on";
    "view";
    "set!";
    "update!";
    "send";
    "ns";
    "quote";
    "quasiquote";
    "await";
    "unquote";
    "unquote-splicing";
  ]

(* Set by the session: which names are macros where the code is analyzed. *)
let is_macro : (string -> bool) ref = ref (fun _ -> false)

(* And which are types. *)
let is_type : (string -> bool) ref = ref (fun _ -> false)

(* And which a value of a type, one it carries included: (enum Shape (Circle Circle)). *)
let is_value : (string -> bool) ref = ref (fun _ -> false)

(* And which names the file gives a value. *)
let is_given : (string -> bool) ref = ref (fun _ -> false)

(* The names the function gives, where the code being analyzed is. *)
let scope : string list ref = ref []
let gives names = scope := names @ !scope

let scoped f =
  let outer = !scope in
  let result = f () in
  scope := outer;
  result

let top_level_only =
  [ "type"; "enum"; "native"; "ocaml"; "macro"; "ns"; "on"; "view" ]
(* [why]: the rule's key in why.txt; most syntax errors are a form's shape. *)
let syntax ?(why = "form") span message =
  Diagnostic.make Syntax span message |> Diagnostic.why why

let fail ?why span message = Diagnostic.fail (syntax ?why span message)

let fail_usage ?why span message usage =
  Diagnostic.fail (syntax ?why span message |> Diagnostic.note usage)

(* A fix of what [first] to [last] holds: each of [edits], in order, puts a text
   from one place to another. *)
let edited (first : Reader.node) (last : Reader.node) edits =
  let span = { first.span with stop = last.span.stop } in
  let edit text (start, stop, mark) =
    let start = start - span.start and stop = stop - span.start in
    String.sub text 0 start ^ mark ^ String.sub text stop (String.length text - stop)
  in
  Diagnostic.Edit (span, fun text -> Some (List.fold_left edit text (List.rev edits)))

(* The fix that writes the word [node] is as [word], where the program wrote it. *)
let respelled (node : Reader.node) word =
  let edit text = if node.form = Symbol text then Some word else None in
  Diagnostic.fix (Edit (node.span, edit))

(* The fix for clauses from [forms] on, flat ones among them: each
   pattern and the form after it in brackets, the clauses in brackets left as
   they are. None when a pattern has nothing after it. *)
let bracketed (forms : Reader.node list) =
  let rec marks = function
    | [] -> Some []
    | ({ form = Vector (_ :: _ :: _); _ } : Reader.node) :: rest -> marks rest
    | (p : Reader.node) :: (b : Reader.node) :: rest ->
        let start = p.span.start and stop = b.span.stop in
        Option.map (fun m -> (start, start, "[") :: (stop, stop, "]") :: m) (marks rest)
    | [ _ ] -> None
  in
  match (marks forms, List.rev forms) with
  | Some m, last :: _ -> Some (edited (List.hd forms) last m)
  | _ -> None

let reserved name = name = "nil" || List.mem name special_forms || !is_macro name

(* Types and constructors start with an uppercase letter, after any module prefix. *)
let is_upper name =
  let base =
    match String.rindex_opt name '/' with
    | Some i -> String.sub name (i + 1) (String.length name - i - 1)
    | None -> name
  in
  base <> "" && base.[0] >= 'A' && base.[0] <= 'Z'

(* What a call does is in its type, so no name but set! and update! ends in !. *)
let no_bang name span =
  if bang name then
    let edit text = if text = name then Some (unbang name) else None in
    let d =
      syntax ~why:"set-names" span
        (Printf.sprintf
           "`%s` cannot be used as a name: only set! and update! end in !" name)
    in
    Diagnostic.fail (if name = "!" then d else Diagnostic.fix (Edit (span, edit)) d)

let check_variable name span =
  if name = "nil" then
    Diagnostic.fail
      (syntax ~why:"no-nil" span "there is no `nil` in this language"
      |> Diagnostic.note
           "use Option for a value that may be missing: None or (Some value)");
  let form = List.mem name special_forms in
  if form || !is_macro name then
    fail_usage ~why:"not-a-value" span
      (Printf.sprintf "`%s` is a %s and cannot be used as a value" name
         (if form then "special form" else "macro"))
      (Printf.sprintf "call it directly, as in (%s ...)" name);
  no_bang name span

(* A name with dots, as window.innerWidth, reaches into the JavaScript value named
   before them: that name, and the ones after. *)
let dotted span name =
  let start = match String.rindex_opt name '/' with Some i -> i + 1 | None -> 0 in
  match String.index_from_opt name start '.' with
  | None -> None
  | Some i ->
      let path = String.sub name (i + 1) (String.length name - i - 1) in
      let path = String.split_on_char '.' path in
      if i = start || List.mem "" path then
        fail_usage ~why:"javascript" span "a dot goes between two names"
          "it reaches into JavaScript: window.innerWidth, or (console.log \"hi\")";
      Some (String.sub name 0 i, path)

let no_dot span name =
  if dotted span name <> None then
    fail_usage ~why:"javascript" span
      (Printf.sprintf "`%s` cannot be used as a name: it has a dot in it" name)
      "a dot reaches into JavaScript, as in window.innerWidth"

let misplaced_type (node : Reader.node) =
  fail_usage ~why:"written-types" node.span
    "a type is written on a name, a let's, a pattern's or a function's parameter, or \
     after a function's parameters"
    "for example: (fn area [width::Int height::Int]::Int (* width height))"

let binding (node : Reader.node) =
  match node.form with
  | Symbol name when reserved name ->
      let reason =
        if name = "nil" then "there is no nil in this language"
        else if List.mem name special_forms then "it is a special form"
        else "it is a macro"
      in
      fail ~why:"names" node.span
        (Printf.sprintf "`%s` cannot be used as a name: %s" name reason)
  | Symbol name when is_upper name ->
      fail_usage ~why:"names" node.span
        (Printf.sprintf
           "`%s` cannot be used as a name: names starting with an uppercase letter are \
            for types and constructors"
           name)
        "start the name with a lowercase letter"
  | Symbol "&" ->
      fail_usage ~why:"names" node.span "`&` cannot be used as a name"
        "only a macro takes the rest of what it is given: (macro all [first & rest] ...)"
  | Symbol "|" ->
      fail_usage ~why:"names" node.span "`|` cannot be used as a name"
        "it stands for a map's other keys: {:name n | _}"
  | Symbol name ->
      no_dot node.span name;
      no_bang name node.span;
      name_at name node.span
  | List [ { form = Symbol "::"; _ }; _; _ ] -> misplaced_type node
  | _ ->
      fail_usage node.span "expected a name (a symbol) here"
        "for example: (let total 3), or (fn add [a b] (+ a b))"

(* Local names cannot contain '/', so a qualified global name in a macro's
   expansion can never be captured by a local. *)
let local (node : Reader.node) =
  let b = binding node in
  (match String.rindex_opt b.name '/' with
  | Some i when b.name <> "/" ->
      let after = String.sub b.name (i + 1) (String.length b.name - i - 1) in
      Diagnostic.fail
        (syntax ~why:"names" node.span
           (Printf.sprintf
              "`%s` cannot be used as a local name: local names cannot contain /" b.name)
        |> Diagnostic.fix (Edit (b.name_span, fun _ -> Some after)))
  | _ -> ());
  b

(* A let's name or a parameter, with its written type if it has one. *)
let typed (name_of : Reader.node -> binding) (node : Reader.node) =
  match node.form with
  | List [ { form = Symbol "::"; _ }; name; ty ] ->
      { (name_of name) with written = Some ty }
  | _ -> name_of node

(* A value under a written (Buffer a), a let's or what a function gives, is given as
   buffer gives it: a copy where something else holds it. The call is where the name
   and type are. *)
let promised (b : binding) (value : expr) =
  match b.written with
  | Some ({ form = List ({ form = Symbol "Buffer"; _ } :: _); _ } as w) ->
      let span = { w.span with start = b.name_span.start } in
      fresh span (Call { func = fresh span (Var "buffer"); args = [ value ] })
  | _ -> value

let unique what names =
  let seen = Hashtbl.create 8 in
  List.iter
    (fun (name, span) ->
      if Hashtbl.mem seen name then
        fail ~why:"names" span (Printf.sprintf "the %s `%s` appears twice" what name);
      Hashtbl.add seen name ())
    names

(* Only a type can abbreviate an Option field. *)
let optional_key key =
  if String.ends_with ~suffix:"?" key then Some (String.sub key 0 (String.length key - 1))
  else None

let rec pattern (node : Reader.node) =
  let make ?(written = Some node) pat =
    { pat; pat_span = node.span; written; made = node.origin <> None; takes = None }
  in
  match node.form with
  | Symbol "_" -> make ~written:None PWild
  | Symbol name when is_upper name -> make (PCtor (name, []))
  | Symbol _ -> make ~written:None (PVar (local node).name)
  (* name::Type: the type the name has, which decodes what comes from outside. *)
  | List [ { form = Symbol "::"; _ }; ({ form = Symbol name; _ } as n); t ]
    when not (is_upper name) ->
      make ~written:(Some t) (PVar (local n).name)
  | Int n | Hex n -> make (PInt n)
  | Float f -> make (PFloat f)
  | Str s -> make (PStr s)
  | Bool b -> make (PBool b)
  | List ({ form = Symbol name; _ } :: args) when is_upper name ->
      make (PCtor (name, Util.map_in_order pattern args))
  | Vector items ->
      let rest (n : Reader.node) = n.form = Symbol "&" || n.form = Symbol "|" in
      List.find_opt rest items
      |> Option.iter (fun (n : Reader.node) ->
             fail_usage ~why:"patterns" n.span
               "a vector's pattern names each of its elements, and can't take the rest"
               "for these, in the clause: (first xs) and (drop 1 xs)");
      make (PVector (Util.map_in_order pattern items))
  | Map entries ->
      let others (k, _) = k.Reader.form = Symbol "|" in
      let part ((k : Reader.node), (v : Reader.node)) =
        match k.form with
        | Keyword key -> (
            match optional_key key with
            | None -> ((key, k.span), pattern v)
            | Some name ->
                let option = { v with form = Reader.Symbol "Option" } in
                ((name, k.span), pattern { v with form = List [ option; v ] }))
        | _ ->
            fail_usage ~why:"patterns" k.span "a map's pattern has keywords for its keys"
              "for example: {:name \"Ana\" | _}, where | _ is any other keys"
      in
      let rest, keys = List.partition others entries in
      let parts = Util.map_in_order part keys in
      unique "key" (List.map (fun ((key, span), _) -> (":" ^ key, span)) parts);
      let parts = List.map (fun ((key, _), p) -> (key, p)) parts in
      make (PMap { parts; others = rest <> [] })
  | _ ->
      fail_usage ~why:"patterns" node.span "this is not a pattern"
        "patterns are _, names, literals, types, constructors like (Some x), maps like \
         {:name n | _}, and vectors like [a b]; a clause of a match may start with a \
         condition like (> v 3)"

(* Whether [node] is [word], which a macro may have written. *)
let is_word word (node : Reader.node) =
  match node.form with Symbol s -> Reader.written s = word | _ -> false

(* A with's clause for when every step has its value. *)
let is_ok (clause : Reader.node) =
  match clause.form with Vector (p :: _) -> is_word "Ok" p | _ -> false

(* A clause's name alone, which compares with what the name holds. *)
let is_name (node : Reader.node) =
  match node.form with Symbol n -> n <> "_" && not (is_upper n) | _ -> false

let only_asks =
  "it runs for values its clause doesn't take: do this before the match, or in the \
   clause's lines"

(* A clause of a match that starts with an operation, as (> v 3): a condition,
   whose clause takes the values it is true of. *)
let is_condition (node : Reader.node) =
  match node.form with
  | List ({ form = Symbol s; _ } :: _) -> not (is_upper s || s = "::")
  | List (_ :: _) -> true
  | _ -> false

(* A clause that has its [test], if any. *)
let tested (p, test, body) =
  let only condition =
    let kind = If { condition; then_branch = body; else_branch = fresh body.span Pass } in
    fresh body.span kind
  in
  (p, Option.fold test ~none:body ~some:only)

(* The name holding the names a branch line changes, when it changes more than
   one: no program can write it, since it has a space. Taking it apart does
   not use it up. *)
let joined_name (form : Reader.node) = Printf.sprintf "changed %d" form.span.start
let joined name = String.starts_with ~prefix:"changed " name

(* What a line run for what it does gives, an @ line's or a set! line's, is
   named so, which no program can write either. *)
let ran = "line ran"

let rec pattern_vars p =
  match p.pat with
  | PVar name -> [ (name, p.pat_span) ]
  | PCtor (_, args) | PVector args -> List.concat_map pattern_vars args
  | PMap { parts; _ } -> List.concat_map (fun (_, p) -> pattern_vars p) parts
  | _ -> []

(* A name in a pattern is new: one that has a value would read as a comparison.
   [value]: the name matched, if a match's value is one. *)
let new_names ?value (node : Reader.node) p =
  let names = pattern_vars p in
  unique "name" names;
  let given n = List.mem n !scope || !is_given n in
  let rec compares p =
    match p.pat with
    | PVar n -> p.written = None && given n
    | PCtor (_, ps) | PVector ps -> List.for_all compares ps
    | PWild | PMap _ -> false
    | _ -> true
  in
  (* A clause that is a name alone is the value of that name first. *)
  let is_value (t : Reader.node) =
    match t.form with Symbol t -> !is_value t | _ -> false
  in
  let taken (n, span) =
    let error note =
      "`" ^ n ^ "` already has a value, and a name in a pattern is a new one"
      |> syntax ~why:"patterns" span
      |> Diagnostic.note ("use another name here" ^ note)
    in
    Diagnostic.fail
      (match (value, p) with
      | Some v, { pat = PVar _; written = Some t; _ }
        when v = n && List.mem v !scope && not (is_value t) ->
          let t = Reader.to_source t in
          let d = error (Printf.sprintf ", or just the type, which `%s` then has" v) in
          if String.contains t '_' then d
          else Diagnostic.fix (Edit (span, fun _ -> Some t)) d
      | Some v, _ when compares p ->
          let whole = Reader.to_source node in
          error (Printf.sprintf ", or compare with it: [(= %s %s) ...]" v whole)
      | _ -> error "")
  in
  Option.iter taken (List.find_opt (fun (n, _) -> given n) names)

(* A clause of [what] takes no conditions, so no name alone. *)
let no_comparison what (node : Reader.node) =
  if is_name node then
    fail_usage ~why:"patterns" node.span
      (Printf.sprintf "a name alone compares, and a clause of %s takes a pattern" what)
      (Printf.sprintf "[_ ...] takes whatever is left, and [%s::Type ...] names it"
         (Reader.to_source node))

(* A let names a value: what may fail is unwrapped by a form that chooses. *)
let no_clauses (form : Reader.node) =
  fail_usage ~why:"let-clauses" form.span "a let is a name and a value, with no clauses"
    "a value that may fail is unwrapped with match, or with with for several steps: \
     (match (parse-age text) [(Ok age) age] [(Err why) 0])"

(* A line that does nothing. Infer finds the calls that do. *)
let nothing span =
  fail_usage ~why:"body-lines" span "this line does nothing: its value is not used"
    "a body's last form gives its value; the lines before it name values with let, and \
     change them with set!"

(* A change that no later line reads does nothing. Infer checks a set! line's,
   after what a function holds of it. *)
let unread name span body =
  if not (List.mem name (Ast.references body)) then
    fail_usage ~why:"body-lines" span
      (Printf.sprintf "`%s` is set here but never read after: this line does nothing"
         (List.hd (String.split_on_char ' ' name)))
      "a change is seen by the lines after it in its body"

let plain_key span key =
  match optional_key key with
  | None -> key
  | Some name ->
      Diagnostic.fail
        (syntax ~why:"keys" span "only a key in a type can end in ?"
        |> Diagnostic.fix (Edit (span, Diagnostic.rekey key name)))

let rec analyze (node : Reader.node) : expr =
  let make kind = fresh ?origin:node.origin node.span kind in
  match node.form with
  | Int n -> make (Int n)
  | Hex n -> make (Hex n)
  | Float f -> make (Float f)
  | Bool b -> make (Bool b)
  | Str s -> make (Str s)
  | Symbol name -> (
      match dotted node.span name with
      | Some (owner, path) -> make (reach node.span "read*" owner path [])
      | None ->
          check_variable name node.span;
          make (Var name))
  | Keyword key -> make (Keyword (plain_key node.span key))
  | Vector items -> make (Vector (Util.map_in_order analyze items))
  | Map entries -> make (Record (record entries))
  | List [] ->
      fail_usage node.span "an empty list () cannot be evaluated"
        "for example: (f) calls f with nothing, and [] is an empty vector"
  | List ({ form = Keyword key; span; _ } :: rest) -> (
      let key = plain_key span key in
      match rest with
      | [ record ] -> make (Get { key; record = analyze record })
      | _ -> fail ~why:"arity" node.span
        (Printf.sprintf "(:%s m) takes exactly one map" key))
  | List ({ form = Symbol "fn"; _ } :: rest) -> make (Fn (fn node.span rest))
  | List ({ form = Symbol "::"; _ } :: _) -> misplaced_type node
  | List ({ form = Symbol "let"; span; _ } :: _) ->
      fail_usage ~why:"body-lines" span
        "let names a value on a line of a body, and gives no value"
        "an expression that needs names is a (do ...): (do (let x 2) (* x x))"
  | List ({ form = Symbol "do"; _ } :: rest) ->
      (* A cond's clause of several lines is a do. *)
      let what = if node.origin = Some "cond" then "clause" else "do" in
      expression_body node.span what [] rest
  | List ({ form = Symbol "later"; _ } :: rest) -> analyze (later node rest)
  | List ({ form = Symbol "with"; _ } :: rest) -> with_ node rest
  | List [ { form = Symbol "send"; _ }; message ] -> make (Send (analyze message))
  | List ({ form = Symbol "send"; _ } :: _) ->
      fail_usage node.span "send takes one message" "for example: (send (Tick now))"
  | List ({ form = Symbol "par/let"; _ } :: rest) ->
      make (scoped (fun () -> par_let node.span rest))
  | List ({ form = Symbol "if"; _ } :: rest) -> make (if_ node.span rest)
  | List ({ form = Symbol "match"; _ } :: rest) -> make (match_ node.span rest)
  | List ({ form = Symbol "cond"; _ } :: rest) -> analyze (cond node rest)
  | List ({ form = Symbol "platform"; _ } :: rest) ->
      let body span = expression_body span "clause" [] in
      let native, js, only = platform_parts node rest body in
      make (Platform { native; js; only })
  | List [ { form = Symbol "quote"; _ }; x ] -> make (Quote x)
  | List [ { form = Symbol "quasiquote"; _ }; x ] -> make (Quasi (quasi x))
  | List ({ form = Symbol (("quote" | "quasiquote") as q); _ } :: _) ->
      fail_usage ~why:"quasiquote" node.span
        (Printf.sprintf "%s takes exactly one form" q)
        (Printf.sprintf "for example: %s(+ 1 2)" (if q = "quote" then "'" else "`"))
  | List ({ form = Symbol ("unquote" | "unquote-splicing"); _ } :: _) ->
      fail_usage ~why:"quasiquote" node.span
        "~ and ~@ are only allowed inside a quasiquote"
        "for example: `(if ~condition ~then-branch ~else-branch)"
  | List ({ form = Symbol "get"; _ } :: rest) -> (
      match rest with
      | target :: (_ :: _ as steps) ->
          let target = analyze target in
          make (Read { target; path = path steps })
      | [ target ] ->
          fail_usage ~why:"paths" node.span "get needs what to read and a path"
            (Printf.sprintf "without a path, the value is %s itself"
               (Reader.to_source target))
      | [] ->
          fail_usage ~why:"paths" node.span "get needs what to read and a path"
            "for example: (get map :key 0)")
  | List ({ form = Symbol (("set" | "update") as op); _ } :: rest) -> change node op rest
  | List (({ form = Symbol "assoc"; _ } as head) :: _)
    when not (List.mem "assoc" !scope || !is_given "assoc") ->
      syntax ~why:"paths" head.span "`assoc` is written `set`"
      |> respelled head "set" |> Diagnostic.fail
  | List (({ form = Symbol (("set!" | "update!") as op); _ } as head) :: rest) -> (
      match rest with
      | { form = Symbol n; _ } :: _ :: path when List.mem n !scope ->
          let d =
            syntax ~why:"set-names" node.span
              (Printf.sprintf "%s changes `%s` for the lines after it, and gives no value"
                 op n)
          in
          Diagnostic.fail (if path = [] then d else respelled head (unbang op) d)
      | ({ form = Symbol _; _ } as n) :: (_ :: _ as more) ->
          make (Change { target = analyze n; value = new_value node op n more })
      | _ ->
          fail_usage ~why:"set-names" node.span
            (Printf.sprintf "%s changes what a name holds: (%s name ...)" op op)
            (Printf.sprintf "for example: (%s count %s)" op
               (if op = "set!" then "0" else "inc")))
  | List [ { form = Symbol "await"; _ }; x ] -> make (Await (analyze x))
  | List ({ form = Symbol "await"; _ } :: _) ->
      fail_usage node.span "@ goes before one task" "for example: @clock/now"
  | List ({ form = Symbol name; span; _ } :: _) when List.mem name top_level_only ->
      fail_usage ~why:"top-level" span
        (Printf.sprintf "%s is only allowed at the top level" name)
        "write it on a line of the file, outside the form it is in"
  | List (({ form = Symbol name; _ } as head) :: args) when dotted head.span name <> None
    ->
      let owner, path = Option.get (dotted head.span name) in
      let given (a : Reader.node) =
        let func = fresh a.span (Var "vastra.js/value") in
        fresh a.span (Call { func; args = [ analyze a ] })
      in
      let args = fresh node.span (Vector (Util.map_in_order given args)) in
      make (reach head.span "call*" owner path [ args ])
  | List (head :: args) ->
      let func = analyze head in
      make (Call { func; args = Util.map_in_order analyze args })

(* What a dotted name says: the native [native] of vastra.js, given the value before
   the dots and the names after. *)
and reach span native name path more =
  let at = { span with stop = span.start + String.length name } in
  check_variable name at;
  let owner = fresh at (Var name) in
  let path = fresh span (Vector (List.map (fun k -> fresh span (Str k)) path)) in
  let func = fresh ~origin:"." span (Var ("vastra.js/" ^ native)) in
  Call { func; args = owner :: path :: more }

and record entries =
  let seen = Hashtbl.create 8 in
  Util.map_in_order
    (fun ((key : Reader.node), value) ->
      match key.form with
      | Keyword name ->
          let name = plain_key key.span name in
          if Hashtbl.mem seen name then
            fail ~why:"maps" key.span (Printf.sprintf "duplicate key :%s" name);
          Hashtbl.add seen name ();
          (name, analyze value)
      | _ ->
          fail_usage ~why:"maps" key.span "map keys must be keywords, like :name"
            "for keys that are data, use a vector of maps: [{:key \"ana\" :value 30}]")
    entries

(* A path: a keyword is a map's key, anything else is computed. *)
and path steps =
  Util.map_in_order
    (fun (s : Reader.node) ->
      match s.form with
      | Keyword k -> Key (plain_key s.span k, s.span)
      | _ -> At (analyze s))
    steps

(* (set value step ... new) and (update value step ... f): the last argument is
   the new value or the function, the others a path. *)
and change node op rest =
  let last = if op = "update" then "a function" else "the new value" in
  match rest with
  | target :: (_ :: _ :: _ as more) ->
      let target = analyze target in
      let steps = List.filteri (fun i _ -> i < List.length more - 1) more in
      let path = path steps in
      let value = analyze (List.nth more (List.length steps)) in
      let kind =
        if op = "update" then Update { target; path; func = value }
        else Set { target; path; value }
      in
      fresh ?origin:node.origin node.span kind
  | _ ->
      let d =
        syntax ~why:"paths" node.span
          (Printf.sprintf "%s needs what to change, a path and %s" op last)
      in
      Diagnostic.fail
        (match rest with
        | [ _; { form = Keyword _; _ } ] | [] | [ _ ] | _ :: _ :: _ :: _ ->
            let given = if op = "update" then "f" else "value" in
            Diagnostic.note (Printf.sprintf "for example: (%s map :key %s)" op given) d
        | [ target; last ] ->
            let t = Reader.to_source target and last = Reader.to_source last in
            let value = if op = "update" then Printf.sprintf "(%s %s)" last t else last in
            let said = "with no step to take, the new value is " ^ value in
            let d = Diagnostic.note said d in
            if is_name target then
              Diagnostic.note
                (Printf.sprintf "(%s! %s %s) changes what `%s` holds" op t last t) d
            else d)

and fn span rest =
  let usage = "for example: (fn [params] body)" in
  let lambda (taken : Reader.node) params gives body =
    let params = Util.map_in_order (typed local) params in
    unique "parameter" (List.map (fun b -> (b.name, b.name_span)) params);
    let last = promised { (name_at "" taken.span) with written = gives } in
    let own = List.map (fun b -> b.name) params in
    { params; gives; body = fst (body_of ~last span "fn" own body) }
  in
  match rest with
  | [] -> fail_usage span "fn needs a parameter vector and a body" usage
  | ({ form = Vector params; _ } as taken) :: body -> lambda taken params None body
  | {
      form =
        List [ { form = Symbol "::"; _ }; ({ form = Vector params; _ } as taken); gives ];
      _;
    }
    :: body ->
      lambda taken params (Some gives) body
  | { form = Symbol _; span; _ } :: _ ->
      fail_usage ~why:"top-level" span
        "a named fn defines a function, on a line of its own"
        "for a function value, leave out the name: (fn [x] ...)"
  | params :: _ -> fail_usage params.span "fn expects a parameter vector, like [x]" usage

(* (fn name "doc"? [params] ...), a line defining a function: its
   docstring and the function. *)
and named_fn span rest =
  match docstring rest with
  | _, ({ form = Symbol _; span; _ } : Reader.node) :: _ ->
      fail_usage span "fn expects a parameter vector, like [x]"
        "for example: (fn name [params] body)"
  | doc, rest -> (doc, fn span rest)

and docstring = function
  | ({ form = Str d; _ } : Reader.node) :: (_ :: _ as rest) -> (Some d, rest)
  | rest -> (None, rest)

(* A body: lines, then its last form, which gives its value. [own]: the
   names it starts with, a function's parameters. [value]: what makes the last
   form's value, and [last]: around it. Also gives the names it changes that it
   does not define. *)
and body_of ?(value = analyze) ?(last = Fun.id) span what own forms =
  match List.rev forms with
  | [] ->
      let example =
        match what with
        | "fn" -> "(fn add [a b] (+ a b))"
        | "macro" -> "(macro twice [x] `(+ ~x ~x))"
        | "on" -> "(on Reset (set! count 0))"
        | "view" -> "(view \"#app\" (html [:p \"hello\"]))"
        | _ -> "(do (let x 2) (* x x))"
      in
      fail_usage span (Printf.sprintf "%s needs a body" what) ("for example: " ^ example)
  | final :: before ->
      scoped @@ fun () ->
      gives own;
      let wrap, changed = lines own (List.rev before) in
      (wrap (last (value final)), List.filter (( <> ) ran) changed)

(* A body that gives a value, a do's or a clause's: a change to a name it
   doesn't own would end with it. *)
and expression_body span what own forms =
  match body_of span what own forms with
  | e, [] -> e
  | _, n :: _ ->
      fail_usage ~why:"body-lines" span
        (Printf.sprintf "this %s changes `%s`, which is not its own name" what n)
        (Printf.sprintf
           "a %s gives a value, and the change would end with it: name a new value \
            with let instead"
           what)

(* Lines, as what they wrap around the rest of their body, and the names they
   change that the body does not define, in order. A name changed here
   counts as the body's from then on, so a later let of it is refused. *)
and lines own = function
  | [] -> (Fun.id, [])
  | form :: more ->
      let wrap, defined, changed = line own form in
      gives defined;
      let changed = List.filter (fun n -> not (List.mem n own)) changed in
      let rest, later = lines (defined @ changed @ own) more in
      ((fun body -> wrap (rest body)), merge changed later)

and merge names more = names @ List.filter (fun n -> not (List.mem n names)) more

(* A line: what it wraps around the rest of the body, the names it defines,
   and those it changes, [ran] among them if it acts. *)
and line own (form : Reader.node) =
  let made kind = fresh ?origin:form.origin form.span kind in
  let named ?(how = Names) b value body =
    made (Let { bindings = [ (b, value) ]; body; how })
  in
  (* _ names what isn't wanted: it is never one of the body's names. *)
  let defines (b : binding) = if b.name = "_" then [] else [ b.name ] in
  let ran () = (named (name_at ran form.span) (analyze form), [], [ ran ]) in
  let fresh (b : binding) =
    if List.mem b.name own && b.name <> "_" then
      fail_usage ~why:"body-lines" b.name_span
        (Printf.sprintf "`%s` is already named in this body" b.name)
        (Printf.sprintf "to change it, write (set! %s value)" b.name)
  in
  match form.form with
  | List ({ form = Symbol "let"; _ } :: rest) -> (
      match rest with
      | [ n; value ] ->
          let b = typed local n in
          fresh b;
          (named b (promised b (analyze value)), defines b, [])
      | _ :: _ :: _ :: _ -> no_clauses form
      | _ ->
          fail_usage form.span "let needs a name and a value" "for example: (let width 16)")
  | List
      ({ form = Symbol "fn"; _ }
      :: ({ form = Symbol _ | List [ { form = Symbol "::"; _ }; _; _ ]; _ } as n)
      :: rest) ->
      let b = local n in
      fresh b;
      gives [ b.name ];
      (named ~how:Recursive b (made (Fn (snd (named_fn form.span rest)))), [ b.name ], [])
  | List
      ({ form = Symbol (("set!" | "update!") as op); _ }
      :: ({ form = Symbol name; _ } as n) :: (_ :: _ as rest))
    when List.mem name !scope ->
      let b = local n in
      (named ~how:Changes b (new_value form op n rest), [], [ b.name ])
  | List (({ form = Symbol (("set" | "update") as op); _ } as head) :: rest) ->
      let d =
        syntax ~why:"set-names" form.span "this line does nothing: its value is not used"
        |> Diagnostic.note
             (Printf.sprintf "%s gives a new value: %s! changes what a name holds" op op)
      in
      Diagnostic.fail
        (match rest with
        | { form = Symbol _; _ } :: _ :: _ -> respelled head (op ^ "!") d
        | _ -> d)
  | List ({ form = Symbol ("if" | "cond" | "match" | "platform" | "do"); _ } :: _) ->
      branch_line form
  (* A line that may change the file's names: a set!, a send or a call, which infer
     checks does; or one that runs a task and goes on when it ends; or a with, whose
     steps may. *)
  | List
      ({ form = Symbol ("await" | "with" | "later" | "send" | "set!" | "update!"); _ }
      :: _)
    ->
      ran ()
  | List ({ form = Symbol f; _ } :: _) when List.mem f special_forms -> nothing form.span
  | List ({ form = Keyword _; _ } :: _) -> nothing form.span
  | List (_ :: _) -> ran ()
  | _ -> nothing form.span

(* The new value a change gives the name [n]: set!'s, from a value, or
   update!'s, from a function of the old one, with or without a path. *)
and new_value (form : Reader.node) op (n : Reader.node) rest =
  match rest with
  | [ value ] when op = "set!" -> analyze value
  | [ f ] ->
      let call = Call { func = analyze f; args = [ analyze n ] } in
      fresh ?origin:form.origin form.span call
  | _ -> change form (unbang op) (n :: rest)

(* (with [name value ...] [Ok line ...] [(Err pattern) line ...] ...): each value
   in turn is matched with (Ok name), whose lines are the steps after it and then
   the Ok clause, and with the Err clauses, which the steps share. The checker makes
   a step that cannot fail a let. *)
and with_ (node : Reader.node) rest =
  let wrong ?fix span message =
    let d = syntax ~why:"with" span message in
    Diagnostic.fail (Option.fold fix ~none:d ~some:(fun fix -> Diagnostic.fix fix d))
  in
  let a_step span = fail_usage ~why:"with" span "a step of with is a name and a value" in
  let steps, forms =
    match rest with
    | { form = Vector (_ :: _ as steps); _ } :: (_ :: _ as forms) -> (steps, forms)
    | _ ->
        fail_usage ~why:"with" node.span
          "with takes its steps in brackets, then its clauses"
          "for example: (with [text @(file/read-text path)] [Ok text] [(Err _) \"\"])"
  in
  let rec pairs = function
    | name :: value :: more -> (name, value) :: pairs more
    | [] -> []
    | [ (name : Reader.node) ] ->
        a_step name.span "for example: [text @(file/read-text path)]"
  in
  let steps = pairs steps in
  as_clauses node steps forms;
  let clauses = clauses_of "with" forms in
  let error ((c : Reader.node), (p : Reader.node), lines) =
    let only = "only an Err stops the steps, so it is all that a clause takes" in
    match p.form with
    | List (err :: _) when is_word "Err" err ->
        let taken = pattern p in
        new_names p taken;
        (taken, expression_body c.span "clause" (List.map fst (pattern_vars taken)) lines)
    | List (ok :: _) when is_word "Ok" ok ->
        let fix = Diagnostic.Edit (p.span, fun _ -> Some "Ok") in
        wrong ~fix p.span "the steps have named what each Ok holds"
    | Symbol n when not (is_upper n) ->
        wrong ~fix:(Edit (p.span, fun name -> Some ("(Err " ^ name ^ ")"))) p.span only
    | _ ->
        fail_usage ~why:"with" p.span only
          "for example: [(Err why) (str \"failed: \" why)]"
  in
  let ok, errors = List.partition (fun (c, _, _) -> is_ok c) clauses in
  let step ((n : Reader.node), value) =
    match n.form with
    | Symbol _ | List [ { form = Symbol "::"; _ }; _; _ ] ->
        (typed local n, n, value, Util.map_in_order error errors)
    | _ -> a_step n.span "name the value here, and take it apart in a clause, with match"
  in
  let steps = Util.map_in_order step steps in
  (* An error's clause has the names around the with. Where it uses one that a step
     hides, the step's becomes another, which no program can write. *)
  let used n (_, _, _, errors) =
    List.exists (fun (_, body) -> List.mem n (references body)) errors
  in
  let own given n =
    if List.mem n given && List.exists (used n) steps then n ^ " step" else n
  in
  let rec chain origin given = function
    | [] -> (
        match ok with
        | [ (c, _, lines) ] ->
            rename (own given) (expression_body c.span "clause" given lines)
        | [] ->
            fail_usage ~why:"with" node.span "this with has no [Ok ...] clause"
              "it says what the with gives when every step has its value"
        | _ :: (c, _, _) :: _ -> wrong c.span "a with has one [Ok ...] clause")
    | (b, n, value, errors) :: more ->
        let scrutinee = rename (own given) (analyze value) in
        let given = if b.name = "_" then given else b.name :: given in
        gives given;
        let name =
          match pattern n with
          | { pat = PVar v; _ } as p -> { p with pat = PVar (own given v) }
          | p -> p
        in
        let ok = { name with pat = PCtor ("Ok", [ name ]); written = Some n } in
        let clauses = (ok, chain "with step" given more) :: errors in
        fresh ~origin node.span (Match { scrutinee; clauses })
  in
  scoped (fun () -> chain "with" [] steps)

(* What a step on an Option is told; and, with a fix, a step written (Ok name) and
   lines in no clause: the name goes without its Ok, and the lines in an Ok clause. *)
and as_clauses (node : Reader.node) steps forms =
  let named ((n : Reader.node), (value : Reader.node)) =
    match n.form with
    | List [ { form = Symbol "Some"; _ }; x ] ->
        fail_usage ~why:"with" n.span "an Option doesn't stop a with: only an Err does"
          (Printf.sprintf
             "give the None a reason, for a clause as [(Err _) ...]: %s \
              (option/to-result %s \"why\")"
             (Reader.to_source x) (Reader.to_source value))
    | List [ { form = Symbol "Ok"; _ }; x ] ->
        [ (n.span.start, x.span.start, ""); (x.span.stop, n.span.stop, "") ]
    | _ -> []
  in
  let names = List.concat_map named steps in
  let is_clause (f : Reader.node) = match f.form with Vector _ -> true | _ -> false in
  let lines =
    match List.find_opt (fun f -> not (is_clause f)) (List.rev forms) with
    | Some last when not (List.exists is_ok forms) ->
        let start = (List.hd forms).span.start and stop = last.span.stop in
        [ (start, start, "[Ok "); (stop, stop, "]") ]
    | _ -> []
  in
  match names @ lines with
  | (start, _, _) :: (_, stop, _) :: _ as edits ->
      syntax ~why:"with" { Reader.start; stop }
        (if names = [] then "what follows the steps of a with is its clauses"
         else "a step of with is a name, which gets what is in the Ok")
      |> (match node.origin with
         | Some m -> Diagnostic.note (Printf.sprintf "in this use of `%s`" m)
         | None -> Diagnostic.fix (edited node node edits))
      |> Diagnostic.fail
  | _ -> ()

(* (later task clause ...): a task that, run with @, starts the task and
   gives back its handle at once. When it ends, what it gives meets the
   clauses, a match's, in a task of their own. Without clauses, the checker
   makes sure the task gives Unit. *)
and later (node : Reader.node) rest =
  let made form = { node with form; origin = Some "later" } in
  let s name = made (Symbol name) and l items = made (List items) in
  match rest with
  | [ task ] -> l [ s "macro/later-dropping"; task ]
  | task :: (_ :: _ as clauses) ->
      (* Checked here, so that an error names later, not the match it makes. *)
      let clauses' = clauses_of "later" clauses in
      List.iter (fun (_, p, _) -> no_comparison "later" p) clauses';
      (* No program can write this name: it has a space. The @ line makes the
         clauses a task, whether they wait or not. *)
      let outcome = s "later outcome" in
      let handler =
        l
          [
            s "fn";
            made (Vector [ outcome ]);
            l [ s "await"; l [ s "task/succeed"; s "unit" ] ];
            l (s "match" :: outcome :: clauses);
          ]
      in
      l [ s "macro/later"; task; handler ]
  | _ ->
      fail_usage ~why:"later" node.span "later needs a task, and clauses for how it ends"
        "for example: @(later (http/get-text url) [(Ok text) ...] [(Err e) ...])"

(* An if, cond, match, platform or do line: a set! in a branch changes the name for the
   rest of the body. A branch is lines, or unit for none. *)
and branch_line (form : Reader.node) =
  let branch own (forms : Reader.node list) =
    match forms with
    | [ unit ] when is_word "unit" unit -> (Fun.id, [])
    | [ { form = List ({ form = Symbol "do"; _ } :: (_ :: _ as forms)); _ } ] | forms ->
        scoped @@ fun () ->
        gives own;
        lines own forms
  in
  match form.form with
  | List ({ form = Symbol "if"; _ } :: rest) ->
      let condition, t, e = if_parts form.span rest (fun n -> branch [] [ n ]) in
      join form [ t; e ] (fun value ->
          let then_branch = fst t (value ()) in
          If { condition; then_branch; else_branch = fst e (value ()) })
  | List ({ form = Symbol "cond"; _ } :: rest) -> branch_line (cond form rest)
  | List ({ form = Symbol "match"; _ } :: rest) ->
      let matching, clauses =
        match_parts form.span rest (fun _ p ->
            branch (List.map fst (pattern_vars p)))
      in
      join form (List.map (fun (_, _, lines) -> lines) clauses) (fun value ->
          let clause (p, test, (wrap, _)) = tested (p, test, wrap (value ())) in
          matching (List.map clause clauses))
  | List ({ form = Symbol "platform"; _ } :: rest) ->
      let native, js, only = platform_parts form rest (fun _ -> branch []) in
      join form [ native; js ] (fun value ->
          let native = fst native (value ()) in
          Platform { native; js = fst js (value ()); only })
  | List ({ form = Symbol "do"; _ } :: forms) ->
      if forms = [] then fail form.span "do needs a body";
      let b = lines [] forms in
      join form [ b ] (fun value -> (fst b (value ())).kind)
  | _ -> nothing form.span

(* A line whose value nothing takes, on its own: a handler's last one, or one at the
   top level that ends by running a task. *)
and alone (form : Reader.node) =
  fst (lines [] [ form ]) (fresh form.span (Var "unit"))

(* The names the branches of a line change: each branch gives them as its
   [value], one name as itself and more in a map, and they are named again
   after the line. A line whose branches only act gives unit. *)
and join (form : Reader.node) branches build =
  let names = List.fold_left (fun names (_, more) -> merge names more) [] branches in
  let acts = List.mem ran names in
  let names = List.filter (( <> ) ran) names in
  if names = [] && not acts then nothing form.span;
  let made kind = fresh ?origin:form.origin form.span kind in
  let var n = made (Var n) in
  let value () =
    match names with
    | [] -> var "unit"
    | [ n ] -> var n
    | _ -> made (Record (List.map (fun n -> (n, var n)) names))
  in
  let joined = made (build value) in
  let named bindings body =
    let bind (n, v) = (name_at n form.span, v) in
    made (Let { bindings = List.map bind bindings; body; how = Names })
  in
  let wrap body =
    List.iter (fun n -> unread n form.span body) names;
    match names with
    | [] -> named [ (ran, joined) ] body
    | [ n ] -> named [ (n, joined) ] body
    | _ ->
        let all = joined_name form in
        let part n = (n, made (Get { key = n; record = var all })) in
        named [ (all, joined) ] (named (List.map part names) body)
  in
  (wrap, [], if acts then names @ [ ran ] else names)

(* (par/let [a (f x) b (g y)] body): the bindings run together, so none
   can use another; Lift refuses one that waits for a task. *)
and par_let span rest =
  let usage = "for example: (par/let [a (f x) b (g y)] (+ a b))" in
  let bindings, body =
    match rest with
    | [] -> fail_usage ~why:"parallel" span
      "par/let needs a binding vector and a body" usage
    | ({ form = Vector parts; _ } as v) :: body ->
        if List.length parts mod 2 <> 0 then
          fail_usage ~why:"parallel" v.span
            "par/let bindings must come in name/value pairs" usage;
        let rec pairs = function
          | n :: value :: rest ->
              let b = typed local n in
              let v = promised b (analyze value) in
              (b, v) :: pairs rest
          | _ -> []
        in
        let bindings = pairs parts in
        gives (List.map (fun (b, _) -> b.name) bindings);
        (bindings, single_body span "par/let" body)
    | v :: _ ->
        fail_usage ~why:"parallel" v.span
          "par/let expects a binding vector, like [name value]" usage
  in
  unique "binding" (List.map (fun (b, _) -> (b.name, b.name_span)) bindings);
  List.iter
    (fun (b, v) ->
      let uses = Ast.references v in
      let other (o, _) = o.name <> b.name && List.mem o.name uses in
      match List.find_opt other bindings with
      | Some (o, _) ->
          Diagnostic.fail
            (syntax ~why:"parallel" v.span
               (Printf.sprintf "`%s` cannot use `%s`: the bindings of par/let run together"
                  b.name o.name)
            |> Diagnostic.note
                 (Printf.sprintf "to use it, bind `%s` in a let around the par/let"
                    o.name))
      | None -> ())
    bindings;
  Par_let { bindings; body }

and if_ span rest =
  let condition, then_branch, else_branch = if_parts span rest analyze in
  If { condition; then_branch; else_branch }

and if_parts : 'a. span -> Reader.node list -> (Reader.node -> 'a) -> expr * 'a * 'a =
 fun span rest branch ->
  match rest with
  | [ c; t; e ] ->
      let condition = analyze c in
      let t = branch t in
      (condition, t, branch e)
  (* No else is unit, which spans the whole if (Ast.no_else). *)
  | [ c; t ] ->
      let condition = analyze c in
      (condition, branch t, branch (Reader.node (Symbol "unit") span))
  | _ ->
      fail_usage span "if expects a condition, a then branch and an else branch"
        "for example: (if condition then else)"

and match_ span rest =
  let matching, clauses =
    match_parts span rest (fun span p lines ->
        expression_body span "clause" (List.map fst (pattern_vars p)) lines)
  in
  matching (List.map tested clauses)

(* What makes the match of its clauses, and each clause's pattern, with its condition
   if it is one, and its [result], from the clause's span, pattern and lines. *)
and match_parts :
      'a.
      span ->
      Reader.node list ->
      (span -> pattern -> Reader.node list -> 'a) ->
      ((pattern * expr) list -> kind) * (pattern * expr option * 'a) list =
 fun span rest result ->
  match rest with
  | [] | [ _ ] ->
      fail_usage span "match needs a value and at least one clause"
        "for example: (match shape [(Circle r) (* r r)] [Square 1])"
  | value :: clauses ->
      let clauses = clauses_of "match" clauses in
      let matched = analyze value in
      let matching clauses = Match { scrutinee = matched; clauses } in
      (* What a name is compared with needs one: the checker gives it this one. *)
      let named = match matched.kind with Var _ as x -> x | _ -> Var "#matched" in
      let equals (p : Reader.node) =
        no_dot p.span (Reader.to_source p);
        if p.form = value.form then
          Diagnostic.fail
            (syntax ~why:"patterns" p.span
               "a name alone compares, and this is the value matched"
            |> Diagnostic.note "_ takes whatever is left"
            |> Diagnostic.fix (Edit (p.span, fun _ -> Some "_")));
        let name = { (analyze p) with origin = Some "match" } in
        let args = [ fresh value.span named; name ] in
        fresh p.span (Call { func = fresh p.span (Var "="); args })
      in
      let value = match value.form with Symbol v -> Some v | _ -> None in
      let clause ((c : Reader.node), (p : Reader.node), lines) =
        let test =
          if is_name p then Some (equals p)
          else if is_condition p then Some (condition p)
          else None
        in
        let taken = pattern (if test = None then p else { p with form = Symbol "_" }) in
        let taken = { taken with made = c.origin <> None } in
        new_names ?value p taken;
        (taken, test, result c.span taken lines)
      in
      (matching, Util.map_in_order clause clauses)

(* What each platform's clause gives, by [result], from its span and lines. *)
and platform_parts :
      'a.
      Reader.node ->
      Reader.node list ->
      (span -> Reader.node list -> 'a) ->
      'a * 'a * string option =
 fun node rest result ->
  let usage = "for example: (platform [:native \"desktop\"] [:js \"browser\"])" in
  let named ((c : Reader.node), (p : Reader.node), lines) =
    match p.form with
    | Keyword (("native" | "js") as k) -> ((k, p.span), (c.span, lines))
    | _ -> fail_usage ~why:"platform" p.span "a platform is :native or :js" usage
  in
  let clauses = List.map named (clauses_of "platform" rest) in
  unique "platform" (List.map (fun ((k, span), _) -> (":" ^ k, span)) clauses);
  let part k =
    match List.find_opt (fun ((k', _), _) -> k' = k) clauses with
    | Some (_, (span, lines)) -> result span lines
    | None -> result node.span [ { node with form = Symbol "unit" } ]
  in
  let native = part "native" in
  let js = part "js" in
  match clauses with
  | [] -> fail_usage ~why:"platform" node.span "platform needs a clause" usage
  | [ ((k, _), _) ] -> (native, js, Some k)
  | _ -> (native, js, None)

and condition (node : Reader.node) =
  let e = analyze node in
  if acts e then
    fail_usage ~why:"matching-types" node.span
      "a condition only asks: it can't wait or change anything"
      only_asks
  else e

(* The clauses of a match, cond, platform, with or later, each [pattern line ...]:
   the clause, its pattern and its lines. A flat pair's fix is the pair in
   brackets. *)
and clauses_of what (forms : Reader.node list) =
  let head =
    match what with "cond" -> "test" | "platform" -> "platform" | _ -> "pattern"
  in
  let rec go = function
    | [] -> []
    | ({ form = Vector (p :: (_ :: _ as lines)); _ } as c : Reader.node) :: rest ->
        (c, p, lines) :: go rest
    | { form = Vector _; span; _ } :: _ ->
        fail ~why:"clauses" span
          (Printf.sprintf "a clause of %s needs a %s and its lines: [%s line ...]" what
             head head)
    | p :: rest ->
        let pair =
          match rest with b :: _ -> { p.span with stop = b.span.stop } | [] -> p.span
        in
        let d =
          syntax ~why:"clauses" pair
            (Printf.sprintf "a clause of %s goes in brackets: [%s line ...]" what head)
        in
        (* A macro may have made it from a clause: html, an element. *)
        let made m = Diagnostic.note (Printf.sprintf "in this use of `%s`" m) d in
        let d = Option.fold p.origin ~none:d ~some:made in
        let fixed f = Diagnostic.fix f d in
        Diagnostic.fail (Option.fold (bracketed (p :: rest)) ~none:d ~some:fixed)
  in
  go forms

(* (cond [test line ...] ... [_ line ...]) is the ifs it stands for,
   each spanning the whole cond. *)
and cond (node : Reader.node) rest =
  let made form = { node with form; origin = Some "cond" } in
  let body (c : Reader.node) = function
    | [ line ] -> line
    | lines ->
        let do_ = { c with form = Symbol "do" } in
        { c with form = List (do_ :: lines); origin = Some "cond" }
  in
  let rec ifs = function
    | [ (c, ({ form = Symbol "_"; _ } : Reader.node), lines) ] -> body c lines
    | (_, { form = Symbol "_"; span; _ }, _) :: _ ->
        fail_usage ~why:"clauses" span "`_` can only be the last test of a cond"
          "for example: (cond [(< n 0) \"below\"] [_ \"not below\"])"
    (* As in Clojure, but inside html a [:keyword ...] is an element. *)
    | (_, { form = Keyword "else"; span; _ }, _) :: _ ->
        Diagnostic.fail
          (syntax ~why:"clauses" span "a cond ends with [_ ...], not [:else ...]"
          |> Diagnostic.note "`_` takes what no test before it took, as in a match"
          |> Diagnostic.fix (Edit (span, fun _ -> Some "_")))
    | [ (c, test, lines) ] -> made (List [ made (Symbol "if"); test; body c lines ])
    | (c, test, lines) :: more ->
        made (List [ made (Symbol "if"); test; body c lines; ifs more ])
    | [] ->
        fail_usage ~why:"clauses" node.span "cond needs a clause"
          "for example: (cond [(< n 0) \"below\"] [_ \"not below\"])"
  in
  ifs (clauses_of "cond" rest)

and quasi (n : Reader.node) =
  match n.form with
  | List [ { form = Symbol "unquote"; _ }; e ] -> Unquote (analyze e)
  | List [ { form = Symbol "unquote-splicing"; _ }; _ ] ->
      fail_usage ~why:"quasiquote" n.span "~@ is only allowed inside a list or a vector"
        "for example: `(+ ~@numbers)"
  | Symbol s when String.length s > 1 && String.ends_with ~suffix:"#" s ->
      let name = String.sub s 0 (String.length s - 1) in
      Diagnostic.fail
        (respelled n name
           (syntax ~why:"macro-names" n.span
              (Printf.sprintf "`%s` is written `%s`: the names in a ` are the macro's own"
                 s name)))
  | List items -> Coll (CList, List.map item items)
  | Vector items -> Coll (CVector, List.map item items)
  | Map entries -> Coll (CMap, List.concat_map (fun (k, v) -> [ item k; item v ]) entries)
  | _ -> Leaf n

and item (n : Reader.node) =
  match n.form with
  | List [ { form = Symbol "unquote-splicing"; _ }; e ] -> Splice (analyze e)
  | _ -> Item (quasi n)

and single_body span what = function
  | [] ->
      fail_usage ~why:"parallel" span (Printf.sprintf "%s needs a body" what)
        "for example: (par/let [a (f x) b (g y)] (+ a b))"
  | [ body ] -> analyze body
  | _ :: (extra : Reader.node) :: _ ->
      Diagnostic.fail
        (syntax ~why:"parallel" extra.span
          (Printf.sprintf "a %s body is one expression" what)
        |> Diagnostic.note
             "lines go in a do: (par/let [a (f x) b (g y)] (do (let c (+ a b)) (* c c)))")

(* The core's operators, which take two or more arguments in a call,
   task/race, which races two or more tasks written out, and range, which
   counts from 0 when given one. *)
let operators = [ "+"; "-"; "*"; "/"; "min"; "max"; "task/race"; "range" ]

(* A call to one of them, once names are resolved, so that a local or a
   module's own + is called as written. More arguments fold left, so
   (+ a b c) rounds as C's a + b + c, (- x) negates, and (range n) is
   (range 0 n). The calls made span the one written and say they come from the
   operator, so errors name it. *)
let operator op (e : expr) =
  match e.kind with
  | Call { func; args } -> (
      let func = { func with origin = Some (Option.value func.origin ~default:op) } in
      let call func args = { e with kind = Call { func; args } } in
      match args with
      | [ _; _ ] -> e
      | [ x ] when op = "-" -> call { func with kind = Var "macro/negate" } [ x ]
      | [ n ] when op = "range" ->
          let zero = { n with kind = Int Z.zero; span = func.span; origin = Some op } in
          call func [ zero; n ]
      | a :: b :: more when op <> "range" ->
          List.fold_left (fun left x -> call func [ left; x ]) (call func [ a; b ]) more
      | _ ->
          let takes, example =
            match op with
            | "-" -> ("one or more", "(- x), or (- a b)")
            | "range" -> ("one or two", "(range 5), or (range 2 5)")
            | _ -> ("two or more", Printf.sprintf "(%s a b)" op)
          in
          fail_usage ~why:"arity" e.span
            (Printf.sprintf "`%s` takes %s arguments, but was given %d" op takes
               (List.length args))
            ("for example: " ^ example))
  | _ -> e

let type_name (node : Reader.node) =
  match node.form with
  | Symbol (("Fn" | "Fn!") as name) ->
      fail_usage ~why:"written-types" node.span
        (Printf.sprintf "`%s` is how a function's type is written" name)
        (Printf.sprintf "for example: (fn twice [f::(%s Int Int) x] (f (f x)))" name)
  | Symbol name when is_upper name ->
      no_dot node.span name;
      no_bang name node.span;
      name_at name node.span
  | _ ->
      fail_usage node.span "a type name must start with an uppercase letter"
        "for example: (type Shape ...)"

let type_named (node : Reader.node) =
  let name, params =
    match node.form with
    | List (name :: params) -> (type_name name, Util.map_in_order binding params)
    | _ -> (type_name node, [])
  in
  unique "type parameter" (List.map (fun b -> (b.name, b.name_span)) params);
  (name, params)

(* (type Person {...}) names a map, and (type Never) a type whose values only natives
   give. *)
let type_def (node : Reader.node) head : Reader.node list -> top = function
  | [] ->
      fail_usage node.span "type needs a name" "for example: (type Person {:name String})"
  | [ name ] ->
      let name, params = type_named name in
      Type { name; params; ctors = []; shape = None }
  | [ name; ({ form = Map _; _ } as shape) ] ->
      let name, params = type_named name in
      Type { name; params; ctors = []; shape = Some shape }
  | named :: things ->
      let name, _ = type_named named in
      let map (n : Reader.node) = match n.form with Map _ -> true | _ -> false in
      let is_type (n : Reader.node) =
        match n.form with
        | Symbol n | List ({ form = Symbol n; _ } :: _) ->
            !is_type n || List.mem n [ "Fn"; "Fn!" ] || not (is_upper n)
        | _ -> true
      in
      let first, more = (List.hd things, List.tl things) in
      let wrong = if map first then List.hd more else first in
      let error = syntax ~why:"types" wrong.span "type names a map, and nothing else" in
      let d =
        if more = [] && is_type first then
          let one = Reader.to_source first in
          Diagnostic.note
            (Printf.sprintf
               "write %s where it is used, or keep the two apart: (enum %s (%s %s))" one
               (Reader.to_source named) name.name one)
            error
        else
          let d = Diagnostic.note "new values are listed with enum" error in
          if List.exists map things then d else respelled head "enum" d
      in
      Diagnostic.fail d

(* (enum Suit Cups (Swords Int)) lists new values. *)
let enum_def (node : Reader.node) head (rest : Reader.node list) =
  let usage = "for example: (enum (Option a) None (Some a))" in
  let (name, params), ctors =
    match rest with
    | [] -> fail_usage node.span "enum needs a name" usage
    | [ _ ] ->
        fail_usage ~why:"types" node.span "enum needs the new values it lists" usage
    | [ _; ({ form = Map _; _ } as shape) ] ->
        Diagnostic.fail
          (syntax ~why:"types" shape.span "enum lists new values, and this is a map"
          |> Diagnostic.note "a map is named with type"
          |> respelled head "type")
    | name :: ctors -> (type_named name, ctors)
  in
  let ctor (c : Reader.node) =
    let make head fields =
      { ctor_name = (type_name head).name; fields; ctor_span = c.span; word = None }
    in
    match c.form with
    | Symbol _ -> make c []
    | List (head :: fields) -> make head fields
    | _ ->
        fail_usage c.span "a constructor is a name, or a list of a name and field types"
          usage
  in
  (* A constructor's outside word follows it: Female "female". *)
  let rec ctors_of = function
    | c :: { Reader.form = Str w; _ } :: rest ->
        let c = ctor c in
        { c with word = Some w } :: ctors_of rest
    | c :: rest ->
        let c = ctor c in
        c :: ctors_of rest
    | [] -> []
  in
  let ctors = ctors_of ctors in
  unique "constructor" (List.map (fun c -> (c.ctor_name, c.ctor_span)) ctors);
  unique "outside word"
    (List.filter_map (fun c -> Option.map (fun w -> (w, c.ctor_span)) c.word) ctors);
  Type { name; params; ctors; shape = None }

(* (macro name "doc"? [params & rest] body) *)
(* A macro's name: like any binding, except that it may already be a macro
   (redefining one in the REPL). *)
let macro_name (node : Reader.node) =
  let saved = !is_macro in
  (is_macro := fun _ -> false);
  Fun.protect ~finally:(fun () -> is_macro := saved) (fun () -> binding node)

let macro ~trusted (node : Reader.node) (rest : Reader.node list) =
  let usage =
    "for example: (macro unless [condition then else] `(if ~condition ~else ~then))"
  in
  let name, rest =
    match rest with
    (* js/set is a macro, though set alone is a special form. *)
    | { form = Symbol name; span; _ } :: r when trusted -> (name_at name span, r)
    | n :: r -> (macro_name n, r)
    | [] -> fail_usage node.span "macro needs a name" usage
  in
  let doc, rest = docstring rest in
  match rest with
  | { form = Vector ps; _ } :: body ->
      let rec params = function
        | [] -> ([], None)
        | [ ({ form = Symbol "&"; _ } : Reader.node); r ] -> ([], Some (local r))
        | ({ form = Symbol "&"; span; _ } : Reader.node) :: _ ->
            fail_usage span "& must be followed by exactly one name"
              "for example: (macro all [first & rest] ...)"
        | p :: more ->
            let p = local p in
            let ps, r = params more in
            (p :: ps, r)
      in
      let params, rest_param = params ps in
      let all = params @ Option.to_list rest_param in
      unique "parameter" (List.map (fun b -> (b.name, b.name_span)) all);
      let body = fst (body_of node.span "macro" (List.map (fun b -> b.name) all) body) in
      Macro { name; doc; params; rest = rest_param; body }
  | _ -> fail_usage node.span "macro needs a parameter vector and a body" usage

(* Whether an if or a cond with no else ends by running a task: as after any @ line at
   the top level, nothing takes its value. *)
let runs_alone (node : Reader.node) =
  let rec runs (n : Reader.node) =
    match n.form with
    | List ({ form = Symbol "await"; _ } :: _) -> true
    | List ({ form = Symbol "do"; _ } :: (_ :: _ as lines)) | Vector (_ :: _ as lines) ->
        runs (List.hd (List.rev lines))
    | List [ { form = Symbol "if"; _ }; _; branch ] -> runs branch
    | List ({ form = Symbol "cond"; _ } :: clauses) ->
        let is_last (c : Reader.node) =
          match c.form with Vector ({ form = Symbol "_"; _ } :: _) -> true | _ -> false
        in
        List.exists runs clauses && not (List.exists is_last clauses)
    | _ -> false
  in
  match node.form with
  | List ({ form = Symbol ("if" | "cond"); _ } :: _) -> runs node
  | _ -> false

(* (on pattern ...): a handler, the function that, given an event,
   gives (Some run) where run runs the body if the event matches, else None.
   Code made here says it comes from on: the body is top-level code. *)
let handler (node : Reader.node) (pattern_node : Reader.node) body =
  let value (n : Reader.node) =
    match n.form with
    | List ({ form = Symbol ("if" | "cond" | "match" | "platform" | "do"); _ } :: _) ->
        alone n
    | _ -> analyze n
  in
  let p = pattern pattern_node in
  new_names pattern_node p;
  let made kind = fresh ~origin:"on" node.span kind in
  let run = fst (body_of ~value node.span "on" (List.map fst (pattern_vars p)) body) in
  let thunk = made (Fn { params = []; gives = None; body = run }) in
  let some = made (Call { func = made (Var "Some"); args = [ thunk ] }) in
  let rest =
    match p.pat with
    | PWild | PVar _ -> []
    | _ -> [ (pattern { node with form = Symbol "_" }, made (Var "None")) ]
  in
  (* No program can write this name: it has a space. *)
  let event = name_at "on event" node.span in
  let scrutinee = made (Var event.name) in
  let body = made (Match { scrutinee; clauses = (p, some) :: rest }) in
  let waits = Lift.first_await run <> None in
  let handler = made (Fn { params = [ event ]; gives = None; body }) in
  On { handler; shown = Reader.to_source pattern_node; window = false; waits }

(* (view place ...): what is shown at the place, as (fn [] body). *)
let view (node : Reader.node) (place : Reader.node) body =
  let body = fst (body_of node.span "view" [] body) in
  let draw = Fn { params = []; gives = None; body } in
  View
    {
      place = analyze place;
      draw = fresh ~origin:"view" node.span draw;
      shown = Reader.to_source place;
    }

(* (ns name "doc"? (:require [module :as alias :refer [names]] ...)) *)
let ns (node : Reader.node) (rest : Reader.node list) =
  let usage = "for example: (ns my-app (:require [vastra.file :as file]))" in
  let name, rest =
    match rest with
    | { form = Symbol n; _ } :: r -> (n, r)
    | _ -> fail_usage ~why:"modules" node.span "ns needs a module name" usage
  in
  let rest = match rest with { form = Str _; _ } :: r -> r | r -> r in
  let require (spec : Reader.node) =
    let rec options r = function
      | ({ form = Keyword "as"; _ } : Reader.node) :: { form = Symbol a; _ } :: more ->
          options { r with alias = Some a } more
      | { form = Keyword "refer"; _ } :: { form = Vector names; _ } :: more ->
          let name (n : Reader.node) =
            match n.form with
            | Symbol s ->
                no_bang s n.span;
                s
            | _ -> fail_usage ~why:"modules" n.span "expected a name to refer" usage
          in
          options { r with refer = r.refer @ List.map name names } more
      | [] -> r
      | (other : Reader.node) :: _ ->
          fail_usage ~why:"modules" other.span
            "expected :as alias or :refer [names]" usage
    in
    match spec.form with
    | Vector ({ form = Symbol m; _ } :: opts) ->
        options { module_ = m; alias = None; refer = []; at = spec.span } opts
    | Symbol m -> { module_ = m; alias = None; refer = []; at = spec.span }
    | _ -> fail_usage ~why:"modules" spec.span "expected [module :as alias]" usage
  in
  let import (node : Reader.node) : import =
    match node.form with
    | Vector [ ({ form = Symbol local; _ } as n); { form = Str spec; _ } ]
      when dotted n.span local = None ->
        no_bang local n.span;
        { local; spec = Some spec; import_at = node.span }
    | Symbol local when dotted node.span local = None ->
        no_bang local node.span;
        { local; spec = None; import_at = node.span }
    | _ ->
        fail_usage ~why:"modules" node.span "expected a name, or [name \"module\"]"
          "for example: (:import [dayjs \"dayjs\"] document)"
  in
  let clause (requires, targets, imports) (c : Reader.node) =
    match c.form with
    | List ({ form = Keyword "require"; _ } :: specs) ->
        (requires @ List.map require specs, targets, imports)
    | List ({ form = Keyword "target"; _ } :: ts) ->
        let target (t : Reader.node) =
          match t.form with
          | Keyword (("native" | "js") as k) -> k
          | _ -> fail_usage ~why:"platform" t.span "a target is :native or :js" usage
        in
        unique "target" (List.map (fun t -> (":" ^ target t, t.Reader.span)) ts);
        (requires, targets @ List.map target ts, imports)
    | List ({ form = Keyword "import"; _ } :: specs) ->
        (requires, targets, imports @ List.map import specs)
    | _ ->
        fail_usage ~why:"modules" c.span
          "expected (:require ...), (:target ...) or (:import ...)" usage
  in
  let requires, targets, imports = List.fold_left clause ([], [], []) rest in
  Ns { name; requires; targets; imports }

let analyze_top ~trusted (node : Reader.node) =
  scope := [];
  match node.form with
  | List ({ form = Symbol "let"; _ } :: rest) -> (
      let def name doc value =
        let name = typed binding name in
        Def { name; doc; value = promised name (analyze value) }
      in
      match rest with
      | [ name; value ] -> def name None value
      | [ name; { form = Str doc; _ }; value ] -> def name (Some doc) value
      | _ :: _ :: _ :: _ -> no_clauses node
      | _ ->
          fail_usage node.span "let needs a name and a value" "for example: (let name value)")
  | List
      ({ form = Symbol "fn"; _ }
      :: ({ form = Symbol _ | List [ { form = Symbol "::"; _ }; _; _ ]; _ } as name)
      :: rest) ->
      let name =
        match name.form with
        (* http/get is a function, though get alone is a special form. *)
        | Symbol n when trusted -> name_at n name.span
        | _ -> binding name
      in
      let doc, l = named_fn node.span rest in
      let fn = fresh ?origin:node.origin node.span (Fn l) in
      Def { name; doc; value = fn }
  | List ({ form = Symbol "on"; _ } :: pattern :: (_ :: _ as body)) ->
      handler node pattern body
  | List ({ form = Symbol "on"; _ } :: _) ->
      fail_usage node.span "on needs a pattern and a body"
        "for example: (on Increment (set! total (inc total)))"
  | List ({ form = Symbol "view"; _ } :: place :: (_ :: _ as body)) ->
      view node place body
  | List ({ form = Symbol "view"; _ } :: _) ->
      fail_usage node.span "view needs a place and a body"
        "for example: (view \"#app\" (html [:p \"hello\"]))"
  | List (({ form = Symbol "type"; _ } as head) :: rest) -> type_def node head rest
  | List (({ form = Symbol "enum"; _ } as head) :: rest) -> enum_def node head rest
  | List ({ form = Symbol "macro"; _ } :: rest) -> macro ~trusted node rest
  | List ({ form = Symbol "ns"; _ } :: rest) -> ns node rest
  | List ({ form = Symbol "native"; _ } :: rest) -> (
      if not trusted then
        fail ~why:"top-level" node.span
          "native declarations are only allowed in the prelude";
      match rest with
      | { form = Symbol name; span; _ } :: ty
        :: (([] | [ { form = Keyword "later"; _ } ]) as later) ->
          Native { name = name_at name span; ty; later = later <> []; ocaml = None }
      | _ -> fail node.span "native needs a name and a type")
  | List ({ form = Symbol "ocaml"; _ } :: rest) -> (
      let native name span ty path packages =
        Native
          { name = name_at name span; ty; later = false; ocaml = Some (path, packages) }
      in
      match rest with
      | [ { form = Symbol name; span; _ }; ty; { form = Str path; _ } ] ->
          native name span ty path []
      | [
       { form = Symbol name; span; _ }; ty; { form = Str path; _ };
       { form = Str package; _ };
      ] ->
          native name span ty path [ package ]
      | _ ->
          fail_usage node.span "ocaml needs a name, a type and the OCaml value it is"
            "for example: (ocaml cube-root (Fn Float Float) \"Float.cbrt\")")
  | _ -> Expr (if runs_alone node then alone node else analyze node)
