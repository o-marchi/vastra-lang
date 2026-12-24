(* What vastra build --js writes: a checked program as plain JavaScript. An Int
   is a number while it is a safe integer and a BigInt past that, a Float a
   number, a map an object, a vector an array, a constructor {tag, 0: …}. A task is a generator: a function
   that gives one is a generator function, and a task value one of no
   arguments; the runtime runs them as vastra run does.
   Natives come from runtime.js, only those the program uses. *)

open Vastra
open Ast
open Rewrite
open Ranges

exception Unsupported of string
exception Refused of string

let p = Printf.sprintf
let fail what = raise (Unsupported what)
let unversioned n = List.hd (String.split_on_char ' ' n)

(* Compact output is the default; --readable writes it for a reader. *)
let compact = ref true

(* --live: printed for a page that takes new definitions while it runs. Each of
   the program's names is an entry of $, called through it, and no work assumes
   another definition stays as it is. *)
let live_page = ref false

(* The address of a module that the program imports, for a page: as it is written,
   unless vastra serve finds it. *)
let address = ref Fun.id

(* What a save runs again of a piece of a program printed with --live: always (a
   function, a handler, a view), when its name is among the fresh (a value), or
   never (a top-level expression). What was typed at a page's prompt is not the
   file's: [Typed], typed now, runs once; [Before], typed before, is printed for
   its names and types only. *)
type again = Always | When of string | Never | Typed | Before

let reserved =
  [ "new"; "delete"; "default"; "class"; "function"; "var"; "let"; "const"; "in"; "do";
    "for"; "if"; "else"; "return"; "this"; "switch"; "case"; "typeof"; "void"; "with";
    "yield"; "await"; "import"; "export"; "super"; "null"; "true"; "false"; "try";
    "catch"; "finally"; "throw"; "while"; "break"; "continue"; "enum"; "static";
    (* And what the code printed here and runtime.js call: (enum Value (Error String))
       and (let console 1) would hide it from them. *)
    "Array"; "ArrayBuffer"; "BigInt"; "Date"; "Error"; "Float64Array"; "Infinity";
    "Int16Array"; "Int32Array"; "Int8Array"; "JSON"; "Math"; "NaN"; "Number"; "Object";
    "Reflect"; "Set"; "String"; "Symbol"; "TextDecoder"; "TextEncoder"; "URL";
    "Uint16Array"; "Uint32Array"; "Uint8Array"; "clearTimeout"; "console"; "crypto";
    "document"; "encodeURIComponent"; "fetch"; "globalThis"; "parseInt"; "performance";
    "process"; "requestAnimationFrame"; "setTimeout"; "undefined" ]

(* string/fixed → stringFixed, empty? → isEmpty, @1 → _1, as other signs are a _.
   Signs that would leave nothing, or one sign for another, are words: f+, f*, f-
   and f/ are fPlus, f_, fMinus and fSlash. *)
let camel name =
  let question = String.ends_with ~suffix:"?" name in
  let name = if question then String.sub name 0 (String.length name - 1) else name in
  let name =
    if String.ends_with ~suffix:"-" name && name <> "-" then name ^ "minus"
    else if String.ends_with ~suffix:"/" name && name <> "/" then name ^ "slash"
    else name
  in
  let name =
    String.concat ""
      (List.map
         (function
           | '+' -> "-plus-" | '<' -> "-lt-" | '>' -> "-gt-" | '=' -> "-eq-"
           | c -> String.make 1 c)
         (List.of_seq (String.to_seq name)))
  in
  let words = String.split_on_char '-' (String.map (function '/' | '.' -> '-' | c -> c) name) in
  let words = (if question then [ "is" ] else []) @ List.filter (( <> ) "") words in
  let s = String.concat "" (List.mapi (fun i w -> if i = 0 then w else String.capitalize_ascii w) words) in
  let s = String.map (fun c -> match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> c | _ -> '_') s in
  let s = if s = "" then "_" else s in
  if List.mem s reserved then s ^ "_" else s

let js_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | c when Char.code c < 0x20 -> Buffer.add_string b (p "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let js_float f =
  if Float.is_nan f then "NaN"
  else if Float.is_integer f && Float.abs f < 1e15 then p "%.1f" f
  else if Float.abs f = Float.infinity then if f > 0. then "Infinity" else "-Infinity"
  else
    let plain = List.init 21 (fun k -> p "%.*f" k f) in
    let reads s = float_of_string s = f in
    match List.find_opt reads plain with
    | Some s when Float.abs f >= 1e-6 && Float.abs f < 1e21 -> s
    | _ -> List.find reads [ p "%.15g" f; p "%.16g" f; p "%.17g" f ]

let number s =
  if not !compact then s
  else
    let s = if String.ends_with ~suffix:".0" s then String.sub s 0 (String.length s - 2) else s in
    if String.starts_with ~prefix:"0." s then String.sub s 1 (String.length s - 1) else s

let identifier k =
  k <> "" && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true | _ -> false) k
  && not (match k.[0] with '0' .. '9' -> true | _ -> false)

let key k =
  if k = "__proto__" then "[\"__proto__\"]"
  else if identifier k then k else js_string k

let index_key k =
  match int_of_string_opt k with
  | Some n -> n >= 0 && n < 4294967295 && string_of_int n = k
  | None -> false

(* A name as an object's property, where JavaScript's words are allowed: html/class → class. *)
let property name =
  let c = camel name in
  let n = String.length c in
  if n > 1 && c.[n - 1] = '_' && List.mem (String.sub c 0 (n - 1)) reserved then String.sub c 0 (n - 1) else c
let member k = if identifier k then "." ^ k else "[" ^ js_string k ^ "]"

(* JavaScript's precedences, as far as this printer needs them. *)
let atom = 20 and call = 18 and unary = 14 and mul = 12 and add = 11 and shift = 10 and rel = 9
and eq = 8 and bitand = 7 and bitxor = 6 and bitor = 5 and and_ = 4 and or_ = 3 and ternary = 2
and arrow = 1

let paren level (s, prec) = if prec < level then "(" ^ s ^ ")" else s

(* c ? a : b, on three lines when it is long. *)
let conditional c a b =
  let line = p "%s ? %s : %s" c a b in
  if String.length line <= 76 && not (String.contains line '\n') then line
  else p "%s\n  ? %s\n  : %s" c (String.concat "\n  " (String.split_on_char '\n' a)) (String.concat "\n  " (String.split_on_char '\n' b))

(* Items on one line if they fit, else one a line. *)
let layout ?(trailing = true) opening items closing =
  let line = opening ^ String.concat ", " items ^ closing in
  if String.length line <= 76 && not (String.contains line '\n') then line
  else
    let rec init = function [ _ ] | [] -> [] | x :: rest -> x :: init rest in
    let last = match List.rev items with l :: _ -> l | [] -> "" in
    let short = String.concat ", " (init items) in
    if closing = ")" && String.length short <= 40 && not (String.contains short '\n')
       && last <> "" && String.contains "[{(a" last.[0] && String.contains last '\n'
    then opening ^ (if short = "" then "" else short ^ ", ") ^ last ^ closing
    else
      let n = List.length items in
      let item i l = String.concat "\n" (List.map (fun l -> "  " ^ l) (String.split_on_char '\n' (if trailing || i < n - 1 then l ^ "," else l))) in
      opening ^ "\n" ^ String.concat "\n" (List.mapi item items) ^ "\n" ^ closing
let indent lines =
  List.concat_map (fun l -> List.map (fun l -> if l = "" then l else "  " ^ l) (String.split_on_char '\n' l)) lines
let block lines = String.concat "\n" (indent lines)

(* Whether a type, as the checker writes it, is a task, or a function giving one. *)
let rec is_task (n : Reader.node) =
  match n.form with List ({ form = Symbol "Task"; _ } :: _) -> true | _ -> false

and gives_task (n : Reader.node) =
  match n.form with
  | List ({ form = Symbol ("Fn" | "Fn!"); _ } :: rest) -> (
      match List.rev rest with last :: _ -> is_task last | [] -> false)
  | _ -> false

let is_fn ty =
  String.starts_with ~prefix:"(Fn " ty || String.starts_with ~prefix:"(Fn! " ty

let read_type ty = match Reader.read_all ty with Ok [ n ] -> Some n | _ -> None


(* A value of type [t] may be a vector or a map, which a write may change in place. *)
let may_change (t : Types.t) =
  match t with Var _ | Con (("Vector" | "Buffer"), _) | Record _ -> true | _ -> false

let typed_array t =
  match t with
  | Some (Types.Con ("Float", [])) -> Some "Float64Array"
  | t -> (
      match fixed_type t with
      | Some Num.U32 -> Some "Uint32Array" | Some Num.I32 -> Some "Int32Array"
      | Some Num.U16 -> Some "Uint16Array" | Some Num.I16 -> Some "Int16Array"
      | Some Num.U8 -> Some "Uint8Array" | Some Num.I8 -> Some "Int8Array"
      | None -> None)
let element t =
  match t with Some (Types.Con (("Vector" | "Buffer"), [ a ])) -> Some a | _ -> None


(* Whether [e] is the test of a clause (Clause), which reads only parts of names. *)
let rec test (e : expr) =
  let rec part (e : expr) = match e.kind with Var _ -> true | Get { record; _ } -> part record | _ -> false in
  match e.kind with
  | Bool _ -> true
  | If { condition; then_branch; else_branch } -> List.for_all test [ condition; then_branch; else_branch ]
  | Match { scrutinee; clauses } -> part scrutinee && List.for_all (fun (_, b) -> test b) clauses
  | _ -> false

(* Whether [e] is one JavaScript expression, with no statements inside. *)
let rec simple (e : expr) =
  match e.kind with
  | Match _ -> test e
  | Let _ | Par_let _ -> false
  | If { condition; then_branch; else_branch } -> simple condition && simple then_branch && simple else_branch
  | Call { func; args } -> simple func && List.for_all simple args
  | Vector xs -> List.for_all simple xs
  | Record fs -> List.for_all (fun (_, v) -> simple v) fs
  | Get { record; _ } -> simple record
  | Set { target; value; _ } -> simple target && simple value
  | Task_of x -> simple x
  | _ -> true



(* The functions [e] calls as its last step, whose value is its own: in each
   branch, a let's body, a clause. *)
let rec last_calls (e : expr) =
  match e.kind with
  | Call { func; _ } -> [ func ]
  | If { then_branch; else_branch; _ } -> last_calls then_branch @ last_calls else_branch
  | Let { body; _ } -> last_calls body
  | Match { clauses; _ } -> List.concat_map (fun (_, b) -> last_calls b) clauses
  | _ -> []

(* Whether what [uses] gives for [n], or for those, and so on, comes back to [n]. *)
let comes_back uses n =
  let seen = Hashtbl.create 8 in
  let rec from x =
    List.exists
      (fun y -> y = n || ((not (Hashtbl.mem seen y)) && (Hashtbl.add seen y (); from y)))
      (Option.value (Hashtbl.find_opt uses x) ~default:[])
  in
  from n

(* Lets moved out of expressions to where statements go, so they print as
   statements: what a value names goes before it, and a branching value that
   then holds statements is named itself. A let never moves past code that
   [touches] a vector or a map where one of the two [writes]. *)
let floated ~writes ~touches =
  (* A let lifted out of an expression keeps its names out of the way: given new
     ones, they hide none of the names around it, as (let x 10) would hide x. *)
  let fresh_names (e : expr) = match e.kind with Let _ -> renamed Fun.id [] e | _ -> e in
  let one (e : expr) =
    match e.kind with
    | Match { scrutinee = { kind = Var _; _ }; clauses } -> List.for_all (fun (_, b) -> simple b) clauses
    | _ -> simple e
  in
  let rec stmt (e : expr) =
    match e.kind with
    | Let { bindings; body; how = Names | Changes } -> let_ (List.concat_map value bindings) (stmt body)
    | If _ | Match _ -> let bs, e = branching e in let_ bs e
    | _ -> let bs, e = lift e in let_ bs e
  and value (b, (v : expr)) =
    match (fresh_names v).kind with
    | Let { bindings; body; how = Names | Changes } -> List.concat_map value bindings @ value (b, body)
    | If _ | Match _ -> let bs, v = branching v in bs @ [ (b, v) ]
    | _ -> let bs, v = lift v in bs @ [ (b, v) ]
  and branching (e : expr) =
    match e.kind with
    (* A clause that may pass keeps its test, for the copies that know its types. *)
    | If i when Ast.passes e -> ([], { e with kind = If { i with then_branch = stmt i.then_branch } })
    | If { condition; then_branch; else_branch } ->
        let bs, condition = lift condition in
        (bs, { e with kind = If { condition; then_branch = stmt then_branch; else_branch = stmt else_branch } })
    | Match { scrutinee; clauses } ->
        let bs, scrutinee = lift scrutinee in
        (bs, { e with kind = Match { scrutinee; clauses = List.map (fun (q, b) -> (q, stmt b)) clauses } })
    | _ -> ([], e)
  and lift (e : expr) =
    match (fresh_names e).kind with
    | Let { bindings; body; how = Names | Changes } ->
        let bs = List.concat_map value bindings in
        let more, e = lift body in
        (bs @ more, e)
    | If _ | Match _ ->
        let bs, e = branching e in
        if one e then (bs, e) else let n = made_name "it" in (bs @ [ (binding_of e n, e) ], { e with kind = Var n })
    | Fn l -> ([], { e with kind = Fn { l with body = stmt l.body } })
    | Call _ | Vector _ | Record _ | Get _ | Read _ | Set _ ->
        let before = ref [] and passed = ref [] in
        let e =
          map_children
            (fun c ->
              let bs, c = lift c in
              let c =
                let any f l = List.exists f l and value f (_, v) = f v in
                if any (value writes) bs && any touches !passed
                   || any (value touches) bs && any writes !passed
                then let_ bs c
                else (before := !before @ bs; c)
              in
              passed := c :: !passed;
              c)
            e
        in
        (!before, e)
    | _ -> ([], e)
  in
  stmt

(* Short names in order: a, b, … Z, aa, ab, …, never one of JavaScript's words or [avoid]. *)
let namer avoid =
  let letters = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ" in
  let rec spell i = (if i >= 52 then spell ((i / 52) - 1) else "") ^ String.make 1 letters.[i mod 52] in
  let count = ref 0 in
  let rec next () =
    let s = spell !count in
    incr count;
    if List.mem s reserved || avoid s then next () else s
  in
  next

(* runtime.js's paragraphs that hold code, each named by its first line,
   function x, function* x, const x or let x; "" when it has none of these. *)
let paragraphs () =
  let code chunk = List.filter (fun l -> not (String.starts_with ~prefix:"//" l)) (String.split_on_char '\n' chunk) in
  let name chunk =
    match String.split_on_char ' ' (List.hd (code chunk)) with
    | ("function" | "function*" | "const" | "let") :: n :: _ -> List.hd (String.split_on_char '(' n)
    | _ -> ""
  in
  let chunks = Str.split (Str.regexp "\n\n+") Runtime_source.source in
  List.filter_map (fun c -> if code c = [] then None else Some (name c, c)) chunks

(* runtime.js, a function or a value a paragraph, by its name. *)
let runtime_chunks () = List.filter (fun (n, _) -> n <> "") (paragraphs ())

(* JavaScript without comments, and without the spaces only a reader needs. Only
   for what this printer and runtime.js write: strings in double quotes, and a
   regular expression only where an operator or a keyword comes before it. *)
let word c = match c with 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '$' -> true | _ -> false

(* JavaScript's tokens, without comments and spaces. Only for what this printer
   and runtime.js write: strings in double quotes, and a regular expression only
   where an operator or a keyword comes before it. *)
let tokens src =
  let n = String.length src in
  let operators = [ "==="; "!=="; "..."; "=>"; "=="; "!="; "<="; ">="; "&&"; "||"; "++"; "--"; "??"; "?."; "+="; "-=" ] in
  let before_regex = [ ""; "("; ","; "="; ":"; "["; "!"; "&&"; "||"; "?"; "{"; "}"; ";"; "return"; "=>" ] in
  let until j stop = let rec go j = if stop j then j else go (j + 1) in go j in
  let rec scan i last acc =
    if i >= n then List.rev acc
    else
      let c = src.[i] in
      let take j = let t = String.sub src i (j - i) in scan j t (t :: acc) in
      if c = ' ' || c = '\n' || c = '\t' then scan (i + 1) last acc
      else if c = '/' && i + 1 < n && src.[i + 1] = '/' then scan (until i (fun j -> j >= n || src.[j] = '\n')) last acc
      else if c = '"' then
        (* An escape is two characters, so "\\" ends at its second quote. *)
        let rec close j = if src.[j] = '\\' then close (j + 2) else if src.[j] = '"' then j else close (j + 1) in
        take (close (i + 1) + 1)
      else if c = '/' && List.mem last before_regex then
        let j = until (i + 1) (fun j -> src.[j] = '/' && src.[j - 1] <> '\\') in
        take (until (j + 1) (fun j -> j >= n || not (word src.[j])))
      else if word c then take (until i (fun j -> j >= n || not (word src.[j])))
      else
        let op = List.find_opt (fun o -> i + String.length o <= n && String.sub src i (String.length o) = o) operators in
        take (i + String.length (Option.value op ~default:"x"))
  in
  scan 0 "" []

(* Tokens joined with a space only where two would read as one, and no , or ;
   left before a closing bracket. *)
let join toks =
  let out = Buffer.create 1024 in
  let last = ref "" in
  List.iter
    (fun t ->
      let drop c = Buffer.length out > 0 && Buffer.nth out (Buffer.length out - 1) = c in
      if (t = "}" || t = "]" || t = ")") && drop ',' then Buffer.truncate out (Buffer.length out - 1);
      if t = "}" && drop ';' then Buffer.truncate out (Buffer.length out - 1);
      let l = !last in
      let ends = if l = "" then ' ' else l.[String.length l - 1] in
      if (word ends && word t.[0]) || ((ends = '+' || ends = '-') && t.[0] = ends) then Buffer.add_char out ' ';
      Buffer.add_string out t;
      last := t)
    toks;
  Buffer.contents out

let compactify src = join (tokens src)

(* A name of runtime.js's own, not one of JavaScript's words. *)
let js_name s =
  s <> "" && (match s.[0] with 'a' .. 'z' | 'A' .. 'Z' | '_' | '$' -> true | _ -> false)
  && not (List.mem s ("of" :: "async" :: "instanceof" :: "typeof" :: reserved))

(* Whether token [i] of [t] is a property: after ., or a key in { key: value }.
   runtime.js keeps to what makes this safe: no object shorthand or
   destructuring, so a property is never one of its names. *)
let is_property t i =
  (i > 0 && t.(i - 1) = ".") || (i + 1 < Array.length t && t.(i + 1) = ":" && i > 0 && (t.(i - 1) = "{" || t.(i - 1) = ","))

(* The names a runtime paragraph's tokens [t] declare: its functions', their
   parameters' and its variables', apart from the paragraph's own name. *)
let declared t =
  let n = Array.length t in
  let declared = ref [] in
  let own = if n > 1 && (t.(0) = "const" || t.(0) = "let") then t.(1) else "" in
  let declare s = if js_name s && s <> own && not (List.mem s !declared) then declared := !declared @ [ s ] in
  (* The names inside the brackets that open at [i], at their first level, ...rest
     too; it gives where they close. *)
  let inside i =
    let close = match t.(i) with "(" -> ")" | "[" -> "]" | _ -> "}" in
    let rec go j depth = if j < n && not (depth = 0 && t.(j) = close) then (
        if depth = 0 && js_name t.(j) && List.mem t.(j - 1) [ t.(i); ","; "..." ] then declare t.(j);
        go (j + 1) (match t.(j) with "(" | "[" | "{" -> depth + 1 | ")" | "]" | "}" -> depth - 1 | _ -> depth)) else j in
    go (i + 1) 0
  in
  let back_to_open i =
    let rec go j depth = if t.(j) = "(" && depth = 0 then j else go (j - 1) (match t.(j) with ")" -> depth + 1 | "(" -> depth - 1 | _ -> depth) in
    go (i - 1) 0
  in
  for i = 0 to n - 1 do
    match t.(i) with
    | "const" | "let" when i + 1 < n ->
        let after = if t.(i + 1) = "[" then inside (i + 1) + 1 else (declare t.(i + 1); i + 2) in
        (* let a = 1, b: the name after each comma at the first level *)
        let rec more j depth =
          if j < n && not (depth = 0 && (t.(j) = ";" || t.(j) = "of" || t.(j) = ")")) then (
            if depth = 0 && t.(j) = "," && j + 1 < n then declare t.(j + 1);
            more (j + 1) (match t.(j) with "(" | "[" | "{" -> depth + 1 | ")" | "]" | "}" -> depth - 1 | _ -> depth))
        in
        more after 0
    | "function" ->
        (* function* is two tokens. *)
        let j = if i + 1 < n && t.(i + 1) = "*" then i + 1 else i in
        if j + 2 < n && t.(j + 2) = "(" then ignore (inside (j + 2)) else if j + 1 < n && t.(j + 1) = "(" then ignore (inside (j + 1))
    | "=>" when i > 0 -> if t.(i - 1) = ")" then ignore (inside (back_to_open (i - 1))) else declare t.(i - 1)
    | "catch" when i + 2 < n && t.(i + 1) = "(" -> declare t.(i + 2)
    | _ -> ()
  done;
  !declared

(* What a paragraph uses and doesn't declare: other paragraphs' names,
   JavaScript's, and Vastra's constructors'. *)
let undeclared chunk =
  let t = Array.of_list (tokens chunk) in
  let own = declared t in
  List.sort_uniq compare
    (List.filteri (fun i s -> js_name s && (not (is_property t i)) && not (List.mem s own)) (Array.to_list t))

(* A runtime function's own names, shortened. *)
let shorten chunk =
  let t = Array.of_list (tokens chunk) in
  let declared = declared t in
  let free = List.filter (fun s -> js_name s && not (List.mem s declared)) (Array.to_list t) in
  let next = namer (fun s -> List.mem s free || List.mem s [ "of"; "async" ]) in
  let short = List.map (fun s -> (s, next ())) declared in
  let renamed i s = match List.assoc_opt s short with Some r when not (is_property t i) -> r | _ -> s in
  join (List.mapi renamed (Array.to_list t))

(* Where the program last printed copies a vector or a map, for vastra build. *)
let copied = ref []

let program ~show ?(typed = []) ?entry path source =
  (* As vastra build: a definition may run a task; --show shows it. *)
  let s =
    match Session.check_program ~platform:"js" ~run_tasks:(not show) path source with
    | Error d -> raise (Refused (Diagnostic.render d source path))
    | Ok s -> s
  in
  copied := Session.copy_list s;
  (* For a page's prompt: what was typed there before, as its session took it;
     then [entry], typed now. Where each starts among the forms. *)
  let traced () = List.length (Option.value s.trace ~default:[]) in
  let before = traced () in
  s.elsewhere <- true;
  List.iter
    (fun text ->
      if Result.is_ok (Session.eval_source s text) then
        List.iter (Session.push_result s) s.results)
    typed;
  let now = traced () in
  Option.iter
    (fun text ->
      match Session.eval_source s text with
      | Error d -> raise (Refused (Diagnostic.render d text "prompt"))
      | Ok _ -> ())
    entry;
  let entries = Rewrite.copies_in (List.rev (Option.value s.trace ~default:[])) in
  Rewrite.env := s.state.env;
  Compile.unique_vars entries;
  let acts (top, _, _) =
    match top with Def { value = e; _ } | Expr e -> Ast.acts e | _ -> false
  in
  (* Whether each form is of the program's own part, which runs from its first line to
     its last: its file's are, what the prompt gave, also the definitions it checked
     again for a name it gave a new type, and those of the files it requires once one
     does something at its top. With --live, which gives the handlers of this part
     again at each save, those of every file. *)
  let ours =
    let file = ref "" and started = ref !live_page in
    let of_file (top, _, _) =
      (match top with Ns { name; _ } -> file := name | _ -> ());
      !file
    in
    let files = List.map of_file entries in
    let forms = List.combine files entries in
    let acting = List.filter (fun (_, form) -> acts form) forms in
    let ours i (file, (_, _, shown)) =
      if List.mem_assoc file acting then started := true;
      let required = file <> "" && not (String.starts_with ~prefix:"vastra." file) in
      shown || i >= before || (required && !started)
    in
    List.mapi ours forms
  in
  (* With --live, each definition of the program's own is printed, for the
     prompt, and so is what it uses. *)
  let roots =
    let own ours (top, _, _) =
      match top with
      | Def { name; _ } when !live_page && ours -> [ name.name ]
      | _ -> []
    in
    List.concat (List.map2 own ours entries)
  in
  let how = Compile.globals entries and needed = Compile.needed ~roots entries in
  let used n = Hashtbl.mem needed n in
  let shown n = Infer.shown s.state.env n in
  let tag n = let n = unversioned n in match String.rindex_opt n '/' with Some i -> String.sub n (i + 1) (String.length n - i - 1) | None -> n in
  let tasks = Hashtbl.create 16 and bodies = Hashtbl.create 64 in
  let cell n = Hashtbl.find_opt how n = Some Compile.Cell in
  (* Whether it matters when [e] runs: it reads a name that changes, or acts. *)
  let timely e =
    let seen = Hashtbl.create 8 in
    let rec go (e : expr) =
      match e.kind with
      | Change _ | Send _ | Task_of _ -> true
      | Var n when cell n -> true
      | Var n when Hashtbl.mem seen n -> false
      | Var n ->
          Hashtbl.add seen n ();
          List.exists go (Option.value (Hashtbl.find_opt bodies n) ~default:[])
      (* What makes a task runs none of it. *)
      | Call { func = { kind = Var n; _ }; args } when Hashtbl.mem tasks n ->
          List.exists given args
      | Call { func = { kind = Var n; _ }; _ } when not (Hashtbl.mem bodies n) -> true
      | Call _ when !(e.acts) <> Never -> true
      | _ -> List.exists go (Ast.children e)
    and given e = match e.kind with Fn _ -> false | Var n -> cell n | _ -> go e in
    given e
  in
  (* What gives a task: natives by their written type, functions by their checked one.
     Their call is printed as the task's, which runs all of them when it runs. So a
     function that doesn't wait is one only where that can't be told apart. *)
  List.iter
    (fun (top, outcome, _) ->
      match (top, outcome) with
      | Native { name; ty; _ }, _ ->
          Hashtbl.replace bodies name.name [];
          if gives_task ty then Hashtbl.replace tasks name.name ()
      | Def { name; value = { kind = Fn l; _ }; _ }, Session.Defined { ty; _ } ->
          Hashtbl.replace bodies name.name [ l.body ];
          let task = Option.fold (read_type ty) ~none:false ~some:gives_task in
          if task && (not (cell name.name))
             && (Ast.delayed l.body <> None || not (timely l.body))
          then Hashtbl.replace tasks name.name ()
      | _ -> ())
    entries;
  let gives_task n = Hashtbl.mem tasks n in
  (* The program's own names. Everything else is Vastra's, inside one object, vastra,
     so no name of the program's clashes with one of Vastra's. *)
  let own = Hashtbl.create 32 in
  let owns n = Hashtbl.replace own n () in
  List.iter2
    (fun ours (top, _, _) ->
      match top with
      | (Def { name; _ } | Native { name; _ }) when ours -> owns name.name
      | Type { ctors; _ } when ours ->
          List.iter (fun (c : Ast.ctor) -> owns c.ctor_name) ctors
      | Ns { name; imports; _ } when ours ->
          List.iter (fun (i : Ast.import) -> owns (name ^ "/" ^ i.local)) imports
      | _ -> ())
    ours entries;
  (* What the files import: a module's name, or the platform's. *)
  let imported = Hashtbl.create 8 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Ns { name; imports; _ } ->
          let add (i : Ast.import) = Hashtbl.replace imported (name ^ "/" ^ i.local) i in
          List.iter add imports
      | _ -> ())
    entries;
  let mine = ref false (* printing the program's own code *) and exports = Hashtbl.create 16 in
  (* Compact names never meet a name vastra's own functions use inside it. *)
  let inside = Hashtbl.create 64 in
  List.iter (fun (n, _) -> Hashtbl.replace inside n ()) (runtime_chunks ());
  List.iter
    (fun (top, _, shown) ->
      match top with
      | (Def { name; _ } | Native { name; _ }) when not shown -> Hashtbl.replace inside (camel (unversioned name.name)) ()
      | Type { ctors; _ } -> List.iter (fun (c : Ast.ctor) -> Hashtbl.replace inside (camel (tag c.ctor_name)) ()) ctors
      | _ -> ())
    entries;
  (* Nor a parameter's of a function that prints a value, which calls others. *)
  let fresh = namer (fun n -> Hashtbl.mem inside n || List.mem n [ "d"; "e"; "r"; "v"; "xs" ]) in
  let next_key = namer (fun _ -> false) in
  let vastra = if !compact then fresh () else "vastra" in
  let shorts = Hashtbl.create 16 and keys = Hashtbl.create 16 in
  let short table make n = match Hashtbl.find_opt table n with Some s -> s | None -> let s = make () in Hashtbl.add table n s; s in
  let qualified n =
    let n = unversioned n in
    if String.starts_with ~prefix:"vastra." n then String.sub n 7 (String.length n - 7) else n
  in
  (* html/element is htmlElement inside vastra, and vastra.html.element from the program. *)
  let internal n = camel (qualified n) in
  (* A runtime function is always reached through vastra, even when the
     program has a function of the same name. *)
  let reach ?(runtime = false) n js =
    if !mine && (runtime || not (Hashtbl.mem own n)) then (
      let q = qualified n in
      let modules, name =
        match String.rindex_opt q '/' with
        | Some i -> (String.split_on_char '.' (String.sub q 0 i), String.sub q (i + 1) (String.length q - i - 1))
        | None -> ([], q)
      in
      let base = internal n in
      let suffix = if String.starts_with ~prefix:base js then String.sub js (String.length base) (String.length js - String.length base) else "" in
      let path = modules @ [ property name ^ suffix ] in
      let path = if !compact then [ short keys next_key path ] else path in
      (* A name set! changes is read where it is used, through a getter. *)
      Hashtbl.replace exports path (if Hashtbl.find_opt how n = Some Compile.Cell then "get:" ^ js else js);
      vastra ^ "." ^ String.concat "." path)
    else js
  in
  (* For --live, a later version of a name, typed at the prompt with another
     type, is an entry of its own: the code running keeps calling the one it
     calls. *)
  let version n = match String.split_on_char ' ' n with [ _; v ] -> "_" ^ v | _ -> "" in
  let own_js n =
    if !live_page then "$." ^ camel (shown n) ^ version n
    else if !compact then short shorts fresh n
    else camel (shown n)
  in
  (* const x = v, or for an entry of $, $.x = v. *)
  let declare kw js v = if String.starts_with ~prefix:"$." js then p "%s = %s;" js v else p "%s %s = %s;" kw js v in
  let natives = Hashtbl.create 16 in
  let native n = Hashtbl.replace natives (internal n) (); reach ~runtime:true n (internal n) in
  (* Code that may change a vector or a map, or run what does something. *)
  let writes_here (e : expr) =
    match e.kind with
    | Set _ | Update _ | Change _ | Send _ | Run _ | Await _ | Task_of _ -> true
    | Call { func; _ } -> !(e.acts) <> Never || (match func.kind with Var f -> gives_task f | _ -> false)
    | _ -> false
  in
  let rec writes e = writes_here e || List.exists writes (Ast.children e) in
  (* That, or code that reads one, or a name that changes. *)
  let changing = function
    | Var n -> Hashtbl.find_opt how n = Some Compile.Cell
    | _ -> false
  in
  let rec touches (e : expr) =
    writes_here e
    || changing e.kind
    || (match e.typed with Type t -> may_change t | _ -> false)
    || List.exists touches (Ast.children e)
  in
  (* The program's small functions that run no loop are written out where they
     are called, and so is one called from one place that gives back a map. *)
  let entries =
    let small =
      if !live_page then Hashtbl.create 1
      else
        small_functions entries ~eligible:(fun n ->
            Hashtbl.mem own n && Hashtbl.find_opt how n <> Some Compile.Cell && not (gives_task n))
    in
    let written scope e = floated ~writes ~touches (inline small [] scope e) in
    List.map
      (fun (top, outcome, shown) ->
        let top =
          match top with
          | Def ({ value = { kind = Fn l; _ } as v; _ } as d) ->
              let body = written (List.map (fun (b : binding) -> b.name) l.params) l.body in
              Def { d with value = { v with kind = Fn { l with body } } }
          | Def { value = { kind = Run _; _ }; _ } | Expr { kind = Run _; _ } -> top
          | Def d -> Def { d with value = written [] d.value }
          | Expr e -> Expr (written [] e)
          | t -> t
        in
        (top, outcome, shown))
      entries
  in
  (* The program's functions nothing calls any more are left out. *)
  let ours, entries =
    let bodies = Hashtbl.create 64 and live = Hashtbl.create 64 in
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name; value = { kind = Fn _; _ } as v; _ } when Hashtbl.mem own name.name ->
            Hashtbl.replace bodies name.name v
        | _ -> ())
      entries;
    let rec reach (e : expr) =
      List.iter
        (fun n ->
          if Hashtbl.mem bodies n && not (Hashtbl.mem live n) then (
            Hashtbl.replace live n ();
            reach (Hashtbl.find bodies n)))
        (free e)
    in
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name; _ } when Hashtbl.mem bodies name.name -> ()
        | Def { value = e; _ } | Expr e | On { handler = e; _ } -> reach e
        | View { place; draw; _ } -> reach place; reach draw
        | _ -> ())
      entries;
    let kept (top, _, _) = match top with Def { name = { name; _ }; _ } -> Hashtbl.mem live name || not (Hashtbl.mem bodies name) | _ -> true in
    (* --show shows every definition, used or not; --live keeps them for later. *)
    if show || !live_page then (ours, entries)
    else List.split (List.filter (fun (_, form) -> kept form) (List.combine ours entries))
  in
  (* A branch that lets a vector go gives it to the runtime's spares as it
     starts, for the next copy of its kind and length to be written into. *)
  let rec let_go (e : expr) =
    let e = Rewrite.map_children let_go e in
    let spared (b : expr) =
      List.fold_left
        (fun b -> function
          | Gone x ->
              let at = Ast.fresh b.span in
              let call = at (Call { func = at (Var "#spare"); args = [ at (Var x) ] }) in
              call.typed <- Type Types.unit;
              let_ [ (binding_of b "_", call) ] b
          | _ -> b)
        b (Option.value !(b.copies) ~default:[])
    in
    match e.kind with
    | If { condition; then_branch; else_branch } ->
        let then_branch = spared then_branch and else_branch = spared else_branch in
        { e with kind = If { condition; then_branch; else_branch } }
    | Match m ->
        let clauses = List.map (fun (q, b) -> (q, spared b)) m.clauses in
        { e with kind = Match { m with clauses } }
    | _ -> e
  in
  let entries =
    let told e = let e = local_types e in if asks e then renamed Fun.id [] e else e in
    let go = function
      | Def d -> Def { d with value = told (let_go d.value) }
      | Expr e -> Expr (told (let_go e))
      | On o -> On { o with handler = told o.handler }
      | View v -> View { v with draw = told v.draw }
      | t -> t
    in
    List.map (fun (top, outcome, shown) -> (go top, outcome, shown)) entries
  in
  (* JavaScript grows its stack with every call, where Vastra doesn't for a
     function's last one. So a function whose last step calls a function not
     known by name hands that call back (runtime.js's next), and whoever uses
     the result settles it. These are the program's functions that may hand
     one back, the library's included: those, those that call each other last,
     and those ending with a call to one of them. *)
  let bouncy = Hashtbl.create 16 in
  let functions =
    List.filter_map
      (fun (top, _, _) ->
        match top with
        | Def { name = { name = n; _ }; value = { kind = Fn l; _ } as v; _ } -> Some (n, free v, l)
        | _ -> None)
      entries
  in
  let ends = Hashtbl.create 64 in
  let last_named (f : expr) = match f.kind with Var x -> Some x | _ -> None in
  List.iter
    (fun (n, _, (l : lambda)) ->
      (* A function's call to itself is a loop, but for one filled in later. *)
      let others = List.filter (fun x -> x <> n || cell n) in
      Hashtbl.replace ends n (others (List.filter_map last_named (last_calls l.body))))
    functions;
  List.iter
    (fun (n, _, _) -> if comes_back ends n then Hashtbl.replace bouncy n ())
    functions;
  let rec settle_bouncy () =
    let hands_back (n, globals, (l : lambda)) =
      List.exists
        (fun (f : expr) ->
          match f.kind with
          | Var x when x = n -> false
          | Var x -> (not (List.mem x globals)) || Hashtbl.mem bouncy x
          | _ -> true)
        (last_calls l.body)
    in
    let fresh = List.filter (fun ((n, _, _) as f) -> (not (Hashtbl.mem bouncy n)) && hands_back f) functions in
    List.iter (fun (n, _, _) -> Hashtbl.replace bouncy n ()) fresh;
    if fresh <> [] then settle_bouncy ()
  in
  (* A name given its value by a call, as (let jump-twice (twice jump)) is,
     holds whatever the call made: a function that may hand a call back. *)
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = { kind = Fn _; _ }; _ } -> ()
      | Def { name; _ } -> Hashtbl.replace bouncy name.name ()
      | _ -> ())
    entries;
  settle_bouncy ();
  if !live_page then List.iter (fun (n, _, _) -> if Hashtbl.mem own n then Hashtbl.replace bouncy n ()) functions;
  let written = Hashtbl.create 64 in
  List.iter (fun (n, _, _) -> Hashtbl.replace written n ()) functions;
  (* A function of any type, or a value that holds one, gets a copy per types it is used
     at, so its body knows its numbers, and how to print or compare what it is given:
     the variables it is told, its type and what it is. *)
  let generics = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name; _ }; value = { typed = Generic (vars, t); _ } as v; _ } ->
          Hashtbl.replace generics name (vars, t, v)
      | Def { name = { name; _ }; value = { typed = Type t; _ } as v; _ }
        when by_use v t && not (cell name) ->
          Hashtbl.replace generics name ([], t, v)
      | _ -> ())
    entries;
  (* While a copy is printed, the types of its variables. *)
  let copying = ref [] and copies = Hashtbl.create 16 and wanted = Queue.create () in
  let resolve n = match retyped !copying (Literal n) with Literal n -> n | _ -> n in
  let def_name n = if Hashtbl.mem own n then own_js n else internal n in
  let needed = Hashtbl.create 64 in
  let global n =
    match unversioned n with
    (* At a page's prompt, the values given last, which the page keeps. *)
    | ("*1" | "*2" | "*3") as r -> p "$[%s]" (js_string r)
    | _ when Hashtbl.mem generics n ->
        fail ("generic " ^ n ^ " used without its types")
    | _ -> Hashtbl.replace needed n (); reach n (def_name n)
  in
  (* The copy of [n] for the types of its variables [subst]: the first is n itself. *)
  let digest text = String.sub (Digest.to_hex (Digest.string text)) 0 6 in
  let instance n subst =
    let subst = List.sort compare subst in
    match Hashtbl.find_opt copies (n, subst) with
    | Some js -> js
    | None ->
        let count = Hashtbl.fold (fun (m, _) _ k -> if m = n then k + 1 else k) copies 0 in
        let base = if Hashtbl.mem own n then own_js n else internal n in
        (* For --live, named by its types, so a save that makes copies in another
           order names each as the page has it. *)
        let types () =
          let namer = Types.namer () in
          String.concat " " (List.map (fun (_, t) -> Types.show_with namer t) subst)
        in
        let js =
          if !live_page && subst = [] then base
          else if !live_page then
            base ^ "_" ^ digest (types ())
          else if count = 0 then base
          else base ^ string_of_int (count + 1)
        in
        Hashtbl.add copies (n, subst) js;
        Queue.add (n, subst, js) wanted;
        js
  in


  let ctor_js n = reach n (if Hashtbl.mem own n then own_js n else camel (tag n)) in
  (* Locals: their JavaScript names, fresh within a function. A name the build
     made, as for what a function written out where it is called is given,
     takes none of the program's own names either: it would hide one. *)
  let taken = ref (Hashtbl.create 8) and globals = Hashtbl.create 32 in
  Hashtbl.iter (fun n () -> Hashtbl.replace globals (camel (shown n)) ()) own;
  (* The maps that are a variable for each key, by the names they'd have. *)
  let scalars = Hashtbl.create 8 in
  let bind env n =
    if !compact then (let js = fresh () in ((n, js) :: env, js)) else
    let base = camel (base_name n) and made = String.starts_with ~prefix:"#" n in
    let rec free i =
      let c = if i = 1 then base else base ^ string_of_int i in
      let runtime = (not !mine) && Hashtbl.mem inside c in
      let hides = made && (runtime || Hashtbl.mem globals c) in
      if hides || Hashtbl.mem !taken c then free (i + 1) else c
    in
    let js = free 1 in
    Hashtbl.replace !taken js ();
    (* Another function may have had such a map by this name. *)
    Hashtbl.remove scalars js;
    ((n, js) :: env, js)
  in
  (* An inner function takes fresh names, so it never hides one it uses. *)
  let in_function f = let saved = !taken in taken := Hashtbl.copy saved; let r = f () in taken := saved; r in
  let whole n = if Z.numbits n <= 53 then Z.to_string n else Z.to_string n ^ "n" in
  let literal (e : expr) n =
    match e.typed with
    | Literal t -> (
        match resolve t with
        | Known Num.Int -> whole n
        | Known Num.Float -> number (js_float (Z.to_float n))
        | Known (Num.Fixed f) -> Z.to_string (Num.to_z f (Num.of_z f n))
        | Hidden _ | Other _ -> fail ("a literal of a type not known here"))
    | _ -> whole n
  in
  (* What the checker found an expression to be; a generic function's copy
     knows its number types. *)
  let concrete =
    let known v = Option.value (List.assoc_opt v !copying) ~default:(Types.Var v) in
    Types.map_type (function Types.Var v -> known v | t -> t)
  in
  let type_of (e : expr) =
    match e.typed with
    | Type t | Use (_, t) -> Some (concrete t)
    | Literal t -> (
        match resolve t with Known n -> Some (Types.con (Num.name n)) | _ -> None)
    | _ -> None
  in
  let named t = match t with Some (Types.Con (c, _)) -> c | _ -> "" in
  (* The copy of [n] for this use: number types as the checker told them, the rest
     from the type of [f], or from the arguments [xs] of its call. *)
  let subst_for n (f : expr) xs =
    let vars, t, _ = Hashtbl.find generics n in
    let known t =
      match resolve t with Hidden _ -> fail ("types of " ^ n) | t -> type_told t
    in
    (* None is an Option all the same where nothing says what of. *)
    let bind acc p t =
      let unsaid = Types.map_type (function Var _ -> Types.Gen 0 | t -> t) t in
      bind_types ~vars:true acc p unsaid
      |> List.filter (fun (_, t) -> t <> Types.Gen 0)
    in
    let numbers =
      match f.typed with Use (ns, _) -> List.combine vars (List.map known ns) | _ -> []
    in
    let given acc p x = Option.fold (type_of x) ~none:acc ~some:(bind acc p) in
    let used = given numbers t f in
    match (t, xs) with
    | Types.Fun (ps, _, _), Some xs when List.length ps = List.length xs ->
        List.fold_left2 given used ps xs
    | _ -> used
  in
  let copy_for n f xs = instance n (subst_for n f xs) in
  (* An operator on Ints goes through the runtime, which turns to BigInt past 2^53. *)
  let on_ints (f : expr) =
    match f.typed with Use (t :: _, _) -> resolve t = Known Num.Int | _ -> false
  in
  (* The fixed width an operator works at: its bits are a JavaScript number's. *)
  let fixed_of (f : expr) =
    match f.typed with
    | Use (t :: _, _) -> (match resolve t with Known (Num.Fixed x) -> Some x | _ -> None)
    | _ -> None
  in
  (* [code], kept to the bits of [fx], as JavaScript's 32-bit operations leave it. *)
  let wrapped fx (code, prec) =
    let inner level = paren level (code, prec) in
    match fx with
    | Num.U32 -> (p "%s >>> 0" (inner (shift + 1)), shift)
    | Num.I32 -> (p "%s | 0" (inner (bitor + 1)), bitor)
    | Num.U8 -> (p "%s & 255" (inner (bitand + 1)), bitand)
    | Num.U16 -> (p "%s & 65535" (inner (bitand + 1)), bitand)
    | Num.I8 -> (p "%s << 24 >> 24" (inner (shift + 1)), shift)
    | Num.I16 -> (p "%s << 16 >> 16" (inner (shift + 1)), shift)
  in
  let is_literal (e : expr) = match e.kind with Int _ | Hex _ | Float _ | Str _ | Bool _ -> true | _ -> false in
  (* The fields of maps defined at the top, as written: (get ambient :r) is 0.35. *)
  let records = Hashtbl.create 16 in
  if not !live_page then
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Record fs; _ }; _ } when Hashtbl.find_opt how name.name = Some Compile.Plain ->
          Hashtbl.replace records name.name fs
      | _ -> ())
    entries;
  let field env (e : expr) =
    match e.kind with
    | Get { key; record = { kind = Var n; _ } } | Read { target = { kind = Var n; _ }; path = [ Key (key, _) ] }
      when not (List.mem_assoc n env) ->
        Option.bind (Hashtbl.find_opt records n) (List.assoc_opt key)
    | _ -> None
  in
  (* Whether [e] ends in a call to [self], on some branch. *)
  let rec tail_calls self (e : expr) =
    match e.kind with
    | Call { func = { kind = Var n; _ }; _ } -> n = self
    | If { then_branch; else_branch; _ } -> tail_calls self then_branch || tail_calls self else_branch
    | Match { clauses; _ } -> List.exists (fun (_, b) -> tail_calls self b) clauses
    | Let { body; _ } | Par_let { body; _ } -> tail_calls self body
    | _ -> false
  in
  let rec closes (e : expr) = match e.kind with Fn _ -> true | _ -> List.exists closes (Ast.children e) in
  (* Where the checker told a write or a call to copy: the levels of a path it
     copies, which change is given; code it hasn't seen copies at each. *)
  let told (e : expr) = Option.value !(e.copies) ~default:[] in
  let copies (e : expr) l =
    match (e.kind, !(e.copies)) with
    (* A set of what a set gives back writes what no one else sees: what that
       one copied, or what it was told nothing else sees. *)
    | Set { target = { kind = Set _; _ }; _ }, _ when l = 0 -> false
    | _, None -> true
    | _, Some cs -> List.mem (Level l) cs
  in
  (* A set the checker writes in place at every step of its path. *)
  let in_place (e : expr) =
    match e.kind with
    | Set { path; _ } ->
        not (List.exists (copies e) (List.init (List.length path) Fun.id))
    | _ -> false
  in
  let levels (e : expr) =
    match !(e.copies) with
    | None -> ""
    | Some cs ->
        let level = function Level l -> Some (string_of_int l) | _ -> None in
        p ", [%s]" (String.concat ", " (List.filter_map level cs))
  in
  let copied_part v keys =
    let keys = String.concat ", " (List.map js_string keys) in
    p "%s(%s, [%s])" (native "copied-part") v keys
  in
  let plain_keys = List.for_all (function Key _ -> true | At _ -> false) in
  let keys_then_index path =
    match List.rev path with
    | At i :: keys -> if plain_keys keys then Some (List.rev keys, i) else None
    | _ -> None
  in
  let members keys = String.concat "" (List.map (function Key (k, _) -> member k | At _ -> "") keys) in
  (* A body's value is returned; unit needs none, and nothing at the end. *)
  let returns v =
    if v = "undefined" then [ "return;" ]
    else if String.starts_with ~prefix:"yield " v then
      [ p "return %s(%s);" (native "tail") (String.sub v 6 (String.length v - 6)) ]
    else [ p "return %s;" v ]
  in
  (* Whether the call [e] makes a task to run there and then, and never again. *)
  let at_once (e : expr) =
    match !(e.copies) with Some cs -> List.mem Once cs | None -> false
  in
  let ending lines = match List.rev lines with "return;" :: rest -> List.rev rest | _ -> lines in

  (* The program's functions defined once, by name. *)
  let fns = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn l; _ }; _ } when Hashtbl.find_opt how name.name <> Some Compile.Cell ->
          Hashtbl.replace fns name.name l
      | _ -> ())
    entries;
  let calls, as_value = uses entries in
  let range_of =
    if !live_page then fun _ -> any
    else
      Ranges.analyse ~added:(Ranges.added entries)
        ~cell:(fun n -> Hashtbl.find_opt how n = Some Compile.Cell)
        ~plain:(fun n -> Hashtbl.find_opt how n = Some Compile.Plain)
        entries
  in

  (* A loop called from one place is printed there, inside its caller: no call,
     and a record it gives back can be its fields instead. *)
  let loops = Hashtbl.create 16 in
  if not !live_page then
  Hashtbl.iter
    (fun n (l : lambda) ->
      if tail_calls n l.body && (not (closes l.body)) && (not (gives_task n))
         && called_once (calls, as_value) n l
      then Hashtbl.replace loops n l)
    fns;
  let inlinable env (e : expr) =
    match e.kind with
    | Call { func = { kind = Var f; _ }; args } ->
        Hashtbl.mem loops f && (not (List.mem_assoc f env)) && List.length args = List.length (Hashtbl.find loops f).params
    | _ -> false
  in
  let rec inlines env (e : expr) =
    inlinable env e
    ||
    match e.kind with
    | If { then_branch; else_branch; _ } -> inlines env then_branch || inlines env else_branch
    | Let { body; _ } | Par_let { body; _ } -> inlines env body
    | Match { clauses; _ } -> List.exists (fun (_, b) -> inlines env b) clauses
    | _ -> false
  in
  (* [x] is only read for one of [keys]. *)
  let rec fields_only x keys (e : expr) =
    match e.kind with
    | Get { key; record = { kind = Var n; _ } } | Read { target = { kind = Var n; _ }; path = [ Key (key, _) ] }
      when n = x ->
        List.mem key keys
    | Var n -> n <> x
    | _ -> List.for_all (fields_only x keys) (Ast.children e)
  in

  (* A vector of fixed-width numbers defined at the top, and only read by index,
     there or through a parameter only read so, is a typed array: a U8 a byte. *)
  let rec index_only x (e : expr) =
    match e.kind with
    (* A buffer copied from it copies a typed array in one block. *)
    | Call
        { func = { kind = Var "buffer"; _ }; args = [ { kind = Copy { value; _ }; _ } ] }
      when value.kind = Var x ->
        true
    | Call { func = { kind = Var ("nth" | "count"); _ }; args = { kind = Var n; _ } :: rest } when n = x ->
        List.for_all (index_only x) rest
    | Call { func = { kind = Var f; _ }; args } when Hashtbl.mem fns f && List.exists (fun (a : expr) -> a.kind = Var x) args ->
        let l = Hashtbl.find fns f in
        List.length args = List.length l.params
        && List.for_all2
             (fun (a : expr) (b : binding) ->
               match a.kind with
               | Var n when n = x -> (not (rebinds b.name l.body)) && index_only b.name l.body
               | _ -> index_only x a)
             args l.params
    | Var n -> n <> x
    | _ -> List.for_all (index_only x) (Ast.children e)
  in
  let columns = Hashtbl.create 4 in
  if not !live_page then
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value; _ }
        when Hashtbl.find_opt how name.name = Some Compile.Plain
             && fixed_type (element (type_of value)) <> None ->
          let read (top, _, _) =
            match top with
            | Def { value = e; _ } | Expr e | On { handler = e; _ } -> index_only name.name e
            | View { place; draw; _ } -> index_only name.name place && index_only name.name draw
            | _ -> true
          in
          if List.for_all read entries then
            Hashtbl.replace columns name.name (Option.get (typed_array (element (type_of value))))
      | _ -> ())
    entries;

  (* Whether [v], when it branches, prints as one expression. *)
  let one_expression env (v : expr) =
    match v.kind with
    | Match { scrutinee = { kind = Var n; _ }; clauses } ->
        (List.mem_assoc n env || not (Hashtbl.mem how n)) && List.for_all (fun (_, b) -> simple b) clauses
    | _ -> simple v
  in
  (* The vectors given to a loop that it writes into in place only at indices
     known to be from 0 to some hi, with that hi: they are never replaced, and
     once longer than hi, need no test at each write. *)
  let guards self (l : lambda) params =
    List.filter_map
      (fun (k, (b : binding)) ->
        let top = ref Float.neg_infinity in
        let rec ok (e : expr) =
          match e.kind with
          | Set { target = { kind = Var q; _ } as t; path = [ At i ]; value } when q = b.name ->
              let r = range_of i in
              top := Float.max !top r.hi;
              in_place e && element (type_of t) <> None && r.lo >= 0. && r.hi < 4294967295. && ok i && ok value
          | Set { target = { kind = Var q; _ }; _ } when q = b.name -> false
          | Call { func = { kind = Var f; _ }; args } when f = self ->
              let passed j (a : expr) =
                if j <> k then ok a
                else match a.kind with Var q -> q = b.name | Set { target = { kind = Var q; _ }; _ } -> q = b.name && ok a | _ -> false
              in
              List.for_all Fun.id (List.mapi passed args)
          | Call { func = { kind = Var ("count" | "nth"); _ }; args = { kind = Var q; _ } :: rest } when q = b.name ->
              List.for_all ok rest
          | Call { args; _ } when List.exists (fun (a : expr) -> a.kind = Var b.name) args -> false
          | Fn _ -> not (mentions b.name e)
          | _ -> List.for_all ok (Ast.children e)
        in
        if (not (rebinds b.name l.body)) && ok l.body && !top >= 0. then Some (List.nth params k, !top) else None)
      (List.mapi (fun k b -> (k, b)) l.params)
  in
  let unguarded = ref [] in
  let bits_only = ref false in
  (* Set just before printing a function's last call: it isn't settled. *)
  let tail_call = ref false in
  let written_as = shown in
  (* Each piece is printed once the copies of generic functions are known. *)
  let pieces = ref [] in
  (* Each type's text, a function made once and printed after the program, or
     in the vastra part, for a function of the library's. *)
  let show_helpers = Hashtbl.create 8 and helper_code = ref [] in
  let may_bounce env (f : expr) =
    match f.kind with
    | Keyword _ -> false
    | Var x when List.mem_assoc x env -> true
    | Var x when Hashtbl.mem how x || Analyze.is_upper (tag x) -> Hashtbl.mem bouncy x
    | _ -> true
  in
  (* A function value that may hand a call back, given to code that uses its result. *)
  let bounces env (f : expr) =
    match f.kind with
    | Keyword _ -> false
    | Fn l -> List.exists (may_bounce env) (last_calls l.body)
    | Var x when not (List.mem_assoc x env) -> Hashtbl.mem bouncy x
    | _ -> true
  in
  let natives_of_program = Hashtbl.create 64 in
  List.iter (fun (top, _, _) -> match top with Native { name; _ } -> Hashtbl.replace natives_of_program name.name () | _ -> ()) entries;
  (* A written type, as runtime.js's decode reads it. The constructors it
     names are used, though no code names them. *)
  let in_shapes = Hashtbl.create 4 in
  let rec shape_js (s : Shape.t) =
    match s with
    | Shape.Int -> "\"Int\""
    | Float -> "\"Float\""
    | String -> "\"String\""
    | Bool -> "\"Bool\""
    | Vector s -> p "{ vector: %s }" (shape_js s)
    | Option s -> p "{ option: %s }" (shape_js s)
    | Or (s, default) ->
        let value =
          match default with
          | Whole n -> whole n
          | Decimal f -> js_float f
          | Text s -> js_string s
          | Truth b -> string_of_bool b
          | One k -> ctor_js k
        in
        p "{ or: %s, else: %s }" (shape_js s) value
    | Record keys -> p "{ record: [%s] }" (String.concat ", " (List.map (fun (k, s) -> p "[%s, %s]" (js_string k) (shape_js s)) keys))
    | Words words ->
        List.iter (fun (c, _) -> Hashtbl.replace in_shapes c ()) words;
        p "{ words: [%s] }" (String.concat ", " (List.map (fun (c, w) -> p "[%s, %s]" (js_string w) (ctor_js c)) words))
    | Json -> "\"Json\""
    | Outside -> "\"Outside\""
    | Named s -> p "{ named: %s }" (shape_js s)
    | Again i -> p "{ again: %d }" i
  in
  let rec expr env (e : expr) : string * int =
    let tail = !tail_call in
    tail_call := false;
    let go ?(level = arrow) e = paren level (expr env e) in
    let args xs = List.map go xs in
    let steps path = String.concat ", " (List.map (function Key (k, _) -> js_string k | At i -> go i) path) in
    match e.kind with
    | Match { scrutinee; clauses }
      when test e
           || (match scrutinee.kind with Var n -> List.mem_assoc n env || not (Hashtbl.mem how n) | _ -> false) ->
        let it = fst (expr env scrutinee) in
        let arms =
          List.map
            (fun (pat, body) ->
              let tests, names = pattern it pat in
              (tests, body, List.map (fun (n, access) -> (n, access)) names @ env))
            clauses
        in
        let both (tests, (yes : expr), env) = tests @ if yes.kind = Bool true then [] else [ paren and_ (expr env yes) ] in
        if not (List.for_all (fun (_, (b : expr), _) -> simple b) arms) then
          (p "(() => {\n%s\n})()" (block (ending (stmts env e returns))), call)
        else if (match arms with [ _; (_, { kind = Bool false; _ }, _) ] -> test e | _ -> false) then
          match both (List.hd arms) with [ one ] -> (one, eq) | tests -> (String.concat " && " tests, and_)
        else
          let last = List.length arms - 1 in
          let rec chain i = function
            | [] -> ""
            | (tests, body, env) :: rest ->
                let b = paren ternary (expr env body) in
                if i = last || tests = [] then b
                else conditional (String.concat " && " tests) b (chain (i + 1) rest)
          in
          (chain 0 arms, if List.length arms = 1 then arrow else ternary)
    | (Let _ | Par_let _ | Match _ | If _) when not (simple e) ->
        (p "(() => {\n%s\n})()" (block (ending (stmts env e returns))), call)
    (* A task as a value: a generator function, run when it is called. *)
    | Call { func = { kind = Var ("task/and-then" | "task/succeed"); _ }; _ } ->
        (p "function* () {\n%s\n}" (block (ending (stmts ~task:true env e returns))), arrow)
    (* Code as data is its text: all a built program does with it is show it. *)
    | Quote n -> (js_string (Reader.to_source n), atom)
    | Int n | Hex n -> (literal e n, atom)
    | Float f -> ((if f < 0. then "(" ^ number (js_float f) ^ ")" else number (js_float f)), atom)
    | Bool b -> (string_of_bool b, atom)
    | Str s -> (js_string s, atom)
    | Var n when List.mem_assoc n env -> (List.assoc n env, atom)
    | Var n when Hashtbl.mem imported (unversioned n) -> (
        match Hashtbl.find imported (unversioned n) with
        | { spec = None; local; _ } ->
            (p "%s(%s)" (native "platform") (js_string local), call)
        | _ -> (value_of n, atom))
    | Var n when Analyze.is_upper (tag n) -> (ctor_js n, atom)
    | Var "unit" -> ("undefined", atom)
    (* A function given as a value gives a task that can run again, not one begun. *)
    | Var n when gives_task n ->
        let dots =
          match type_of e with
          | Some (Types.Fun (ps, _, _)) -> List.map (fun _ -> "") ps
          | _ -> [ "..." ]
        in
        let arg dots = dots ^ snd (bind env "a") in
        let args = in_function (fun () -> String.concat ", " (List.map arg dots)) in
        let copied = Hashtbl.mem generics n in
        let f = if copied then reach n (copy_for n e None) else value_of n in
        (p "(%s) => () => %s(%s)" args f args, arrow)
    | Var n when Hashtbl.mem generics n -> (reach n (copy_for n e None), atom)
    | Var (("+" | "-" | "*") as n) when on_ints e -> (native (int_op n), atom)
    | Var "/" -> (native "divide", atom)
    (* A native told the type it gives, as a value: it is given the type first,
       as where it is called. *)
    | Var n when (match e.typed with Told_type _ -> true | _ -> false) ->
        let shape = match e.typed with Told_type s -> shape_js s | _ -> "null" in
        let _, a = bind env "a" in
        (p "(...%s) => %s(%s, ...%s)" a (value_of n) shape a, arrow)
    | Var n -> (
        match operator n with
        | Some op ->
            let _, a = bind env "a" in
            let _, b = bind env "b" in
            (p "(%s, %s) => %s %s %s" a b a op b, arrow)
        | None -> (
            match type_of e with
            (* A native given as a value: a function that calls it as a call is
               written, with the types it is used at. *)
            | Some (Types.Fun (params, _, _)) when Hashtbl.mem natives_of_program n && not (gives_task n) ->
                let names = List.mapi (fun i t -> (p "#arg~%d" i, t)) params in
                let inner, js = List.fold_left (fun (env, js) (a, _) -> let env, j = bind env a in (env, js @ [ j ])) (env, []) names in
                let args = List.map (fun (a, t) -> { e with kind = Var a; typed = Type t }) names in
                (p "(%s) => %s" (String.concat ", " js) (paren ternary (native_call inner n e args)), arrow)
            | _ -> (value_of n, atom)))
    | Vector xs -> (layout "[" (args xs) "]", atom)
    | Record fields ->
        let one = List.map (fun (k, v) -> match go v with js when js = k -> js | js -> p "%s: %s" (key k) js) fields in
        let line = "{ " ^ String.concat ", " one ^ " }" in
        let obj = if String.length line <= 72 then line else layout "{" one "}" in
        if List.exists (fun (k, _) -> index_key k) fields then
          let keys = String.concat ", " (List.map (fun (k, _) -> js_string k) fields) in
          (p "%s(%s, [%s])" (native "ordered-record") obj keys, call)
        else (obj, atom)
    | Get { key = k; record = { kind = Var n; _ } } | Read { target = { kind = Var n; _ }; path = [ Key (k, _) ] }
      when List.mem_assoc n env && Hashtbl.mem scalars (List.assoc n env) ->
        let v = List.assoc k (Hashtbl.find scalars (List.assoc n env)) in
        (v, atom)
    | (Get _ | Read _) when Option.fold (field env e) ~none:false ~some:is_literal -> expr env (Option.get (field env e))
    | Get { key = k; record } -> (go ~level:call record ^ member k, call)
    | Read { target; path } -> (
        match keys_then_index path with
        | Some (keys, i) -> (p "%s(%s%s, %s)" (native "at") (go ~level:call target) (members keys) (go i), call)
        | None when plain_keys path ->
            (go ~level:call target ^ members path, call)
        | None -> (p "%s(%s, [%s])" (native "get-path") (go target) (steps path), call))
    (* Written in place, as the checker says: no one else holds it. *)
    | Set { target; path; value }
      when chain_in_place e <> None || (keys_then_index path <> None && in_place e) -> (
        match (keys_then_index path, chain_in_place e) with
        | Some ([], i), _ -> (
            let b = go ~level:call target and at = go i and v = go value in
            if List.mem b !unguarded then (p "(%s[%s] = %s, %s)" b at v b, atom)
            else
            match inside env b i with
            | Some test when brief v -> (p "%s ? (%s[%s] = %s, %s) : %s(%s, %s, %s)" test b at v b (native "put") b at v, ternary)
            | _ -> (p "%s(%s, %s, %s)" (native "put") b at v, call))
        | _, Some (({ kind = Var _; _ } as base), steps) ->
            let b = go ~level:call base in
            (layout ~trailing:false "(" (List.map (write env b) steps @ [ b ]) ")", atom)
        | _, Some (base, steps) ->
            (* What is not a name is named, so it is computed once. *)
            let _, m = bind env "it" in
            (p "((%s) => (%s))(%s)" m (String.concat ", " (List.map (write env m) steps @ [ m ])) (go base), call)
        | _ -> fail "a vector set in place inside what is not a name")
    (* A map is copied at the levels the checker says, and else written in place. *)
    | Set { target; path; value } when plain_keys path ->
        let rec set level target path =
          let levels = List.init (List.length path) (( + ) level) in
          let here = List.for_all (fun l -> not (copies e l)) levels in
          match path with
          | [ Key (k, _) ] when index_key k ->
              p "%s(%s, %s, %s)" (native "put-index-key") target (js_string k) (go value)
          | _ when here && not (List.exists (function
              | Key (k, _) -> index_key k | At _ -> false) path) ->
              p "(%s%s = %s, %s)" target (members path) (go value) target
          | [ Key (k, _) ] -> p "{ ...%s, %s: %s }" target (key k) (go value)
          | Key (k, _) :: rest ->
              let inner = set (level + 1) (target ^ member k) rest in
              if copies e level then p "{ ...%s, %s: %s }" target (key k) inner
              else p "(%s%s = %s, %s)" target (member k) inner target
          | _ -> fail "a path of keys"
        in
        let t = go ~level:call target in
        (* Written in place, it is named, to be given back. *)
        if Str.string_match (Str.regexp "[A-Za-z_$][A-Za-z0-9_$.]*$") t 0 then
          (set 0 t path, atom)
        else
          let _, it = bind env "it" in
          (p "((%s) => (%s))(%s)" it (set 0 it path) t, call)
    (* An index on the way. *)
    | Set { target; path; value } ->
        let v = go value in
        (* { would open a block. *)
        let v = if String.starts_with ~prefix:"{" v then "(" ^ v ^ ")" else v in
        ( p "%s(%s, [%s], () => %s, true%s)" (native "change") (go target) (steps path) v
            (levels e),
          call )
    | Update { target; path; func } ->
        let f = if bounces env func then p "%s(%s)" (native "settled") (go func) else go func in
        (* What the function is given, with the parts it writes copied. *)
        let f =
          let given = function Arg (0, keys) -> Some keys | _ -> None in
          match List.filter_map given (told e) with
          | [] -> f
          | parts ->
              let old = List.fold_left copied_part "old" parts in
              p "(old) => %s(%s)" (paren call (f, arrow)) old
        in
        ( p "%s(%s, [%s], %s, false%s)" (native "change") (go target) (steps path) f
            (levels e),
          call )
    | Copy ({ value; rerun = true; _ } as c) ->
        let copy = go ~level:ternary { e with kind = Copy { c with rerun = false } } in
        (conditional (List.assoc "#once" env) (go ~level:ternary value) copy, ternary)
    | Copy { value; all = true; _ }
      when (match type_of value with Some (Con ("Task", _)) -> true | _ -> false) ->
        let _, made = bind env "#made" in
        let given = p "return %s(yield %s());" (native "copied-all") made in
        (p "((%s) => function* () {\n%s\n})(%s)" made (block [ given ]) (go value), call)
    | Copy { value; all = true; _ } -> (p "%s(%s)" (native "copied-all") (go value), call)
    | Copy { value; keys; _ } -> (copied_part (go value) keys, call)
    | Fn l ->
        in_function (fun () ->
            let env, params = List.fold_left (fun (env, ps) (b : binding) -> let env, js = bind env b.name in (env, ps @ [ js ])) (env, []) l.params in
            let params = "(" ^ String.concat ", " params ^ ")" in
            if simple l.body && not (List.exists (may_bounce env) (last_calls l.body)) then
              let body = paren ternary (expr env l.body) in
              (* { would open a block. *)
              (p "%s => %s" params (if String.starts_with ~prefix:"{" body then "(" ^ body ^ ")" else body), arrow)
            else (p "%s => {\n%s\n}" params (block (ending (stmts ~back:true env l.body returns))), arrow))
    | If { condition; then_branch; else_branch } -> (
        match (then_branch.kind, else_branch.kind) with
        | _, Bool false -> (go ~level:and_ condition ^ " && " ^ go ~level:(and_ + 1) then_branch, and_)
        | Bool true, _ -> (go ~level:or_ condition ^ " || " ^ go ~level:(or_ + 1) else_branch, or_)
        | _ -> (conditional (go ~level:(ternary + 1) condition) (go ~level:ternary then_branch) (go ~level:ternary else_branch), ternary))
    | Call { func = { kind = Var n; _ }; args = xs } when Analyze.is_upper (tag n) && not (List.mem_assoc n env) ->
        (layout (ctor_js n ^ "(") (args xs) ")", call)
    (* A task's arguments are worked out once, where it is made. *)
    | Call ({ func = { kind = Var n; _ }; args } as c)
      when (not (List.mem_assoc n env)) && gives_task n && List.exists timely args ->
        let inner = ref env and names = ref [] and values = ref [] in
        let arg i (a : expr) =
          if not (timely a) then a
          else
            let name = p "#arg~%d" i in
            let env', js = bind !inner name in
            inner := env'; names := js :: !names; values := fst (expr env a) :: !values;
            { a with kind = Var name }
        in
        let args = List.mapi arg args in
        let task = paren ternary (expr !inner { e with kind = Call { c with args } }) in
        let list l = String.concat ", " (List.rev l) in
        (p "((%s) => %s)(%s)" (list !names) task (list !values), call)
    (* A chain of functions that call each other last always comes back to one
       filled in later, so handing back only the calls to those keeps the stack
       flat. *)
    | Call { func = { kind = Var n; _ } as f; args = xs }
      when not (List.mem_assoc n env || (tail && cell n && Hashtbl.mem bouncy n)) -> (
        let task = gives_task n in
        let settled (x : expr) = { x with kind = Call { func = { x with kind = Var "#settled" }; args = [ x ] } } in
        (* A function written in Vastra settles what it calls itself; a native doesn't. *)
        let xs =
          if Hashtbl.mem written n || String.starts_with ~prefix:"#" n then xs
          else List.map (fun (x : expr) -> match type_of x with Some (Types.Fun _) when bounces env x -> settled x | _ -> x) xs
        in
        let code = native_call env n f xs in
        (* A print is written as console.log, which gives no task to run. *)
        if task && n = "vastra.console/print" then (p "function* () {\n%s;\n}" (fst code), arrow)
        else if task then (p "() => %s" (paren ternary code), arrow)
        else if Hashtbl.mem bouncy n && not tail then (p "%s(%s)" (native "settle") (fst code), call)
        else code)
    | Call { func = { kind = Keyword k; _ }; args = [ r ] } ->
        (go ~level:call r ^ member k, call)
    | Keyword k -> (p "(r) => r%s" (member k), arrow)
    | Call { func; args = xs } when tail -> (p "%s(%s, [%s])" (native "next") (go func) (String.concat ", " (args xs)), call)
    | Call { func; args = xs } -> (p "%s(%s)" (native "settle") (layout (go ~level:call func ^ "(") (args xs) ")"), call)
    | Task_of x -> expr env x
    | Change { target = { kind = Var n; _ }; value } -> (p "%s = %s" (global n) (go value), arrow)
    | Send x -> (p "%s(%s)" (native "send") (go x), call)
    | _ -> fail "this form"
  (* One write of a chain, into the map [b]: an element of a vector, or a key. *)
  and write env b (path, value) =
    match keys_then_index path with
    | Some (keys, i) ->
        let c = b ^ members keys in
        let at = fst (expr env i) and v = fst (expr env value) in
        let slow = p "%s = %s(%s, %s, %s)" c (native "put") c at v in
        if List.mem c !unguarded then p "%s[%s] = %s" c at v
        else (match inside env c i with Some test when brief v -> p "%s ? %s[%s] = %s : %s" test c at v slow | _ -> slow)
    | None -> p "%s%s = %s" b (members path) (fst (expr env value))
  and brief v = String.length v <= 24 && not (String.contains v '\n')
  (* Writes along [steps] as statements, from [q]; a long value is named first. *)
  and writes_into env q steps =
    List.concat_map
      (fun (path, (value : expr)) ->
        let v = fst (expr env value) in
        if brief v then [ write env q (path, value) ^ ";" ]
        else
          let env, js = bind env "#value" in
          [ p "const %s = %s;" js v; write env q (path, { value with kind = Var "#value" }) ^ ";" ])
      steps
  (* The test that index [i] is inside vector [b], when [b] and [i] may be written
     more than once: a write is inline where it is, and put is left for the end,
     where it makes the vector one longer, or past it, where it changes nothing. *)
  and inside env b (i : expr) =
    let at = fst (expr env i) in
    let calls = Str.string_match (Str.regexp ".*[A-Za-z0-9_$)](") at 0 in
    if String.contains b '(' || String.contains at '\n' || calls then None
    else if (range_of i).lo >= 0. then Some (p "%s < %s.length" at b)
    else Some (p "%s >= 0 && %s < %s.length" at at b)
  (* Writes in place along keys, one after the other, from a name: the name
     and each write, in order. *)
  and chain_in_place (e : expr) =
    let writes (e : expr) =
      in_place e
      &&
      match e.kind with
      | Set { path = [ Key (k, _) ]; _ } -> not (index_key k)
      | Set { path; _ } ->
          Option.fold (keys_then_index path) ~none:false
            ~some:(fun (keys, _) -> keys <> [])
      | _ -> false
    in
    let rec chain (e : expr) acc =
      match e.kind with Set { target; path; value } when writes e -> chain target ((path, value) :: acc) | _ -> (e, acc)
    in
    if writes e then Some (chain e []) else None
  (* A call to a global: inline when JavaScript has it, else a function. *)
  and native_call env n f xs =
    let go ?(level = arrow) e = paren level (expr env e) in
    let args xs = List.map go xs in
    (* Read by a bitwise operation, a 32-bit result needs no >>> 0 or | 0 of its
       own: the operation takes its 32 bits however they come. *)
    let raw = !bits_only in
    bits_only := false;
    let wrapped fx code = if raw && (fx = Num.U32 || fx = Num.I32) then code else wrapped fx code in
    let bits ~level (a : expr) =
      (match a.kind with
      | Call { func = { kind = Var m; _ }; _ }
        when (not (List.mem_assoc m env))
             && List.mem m [ "+"; "-"; "*"; "bit/and"; "bit/or"; "bit/xor"; "bit/not"; "bit/shift-left"; "to-u32"; "to-i32" ] ->
          bits_only := true
      | _ -> ());
      let s = go ~level a in
      bits_only := false;
      s
    in
    let small (x : expr) = match x.kind with Int k | Hex k -> Z.geq k Z.zero && Z.lt k (Z.of_int 0x80000000) | _ -> false in
    (* A value going to JavaScript: a JavaScript value as it is, any other encoded. *)
    (* Where a value going to JavaScript holds JavaScript's own values, which go
       as they are, or a Json, by its type: a function there is JavaScript's. *)
    let rec outside (t : Types.t) =
      match t with
      | Types.Con (k, []) when unversioned k = "vastra.js/Value" -> Some "true"
      | Con (k, []) when unversioned k = "vastra.json/Json" -> Some "\"Json\""
      | Con (("Option" | "Vector" | "Buffer"), t :: _) ->
          Option.map (p "[%s]") (outside t)
      | Record row ->
          let rec fields = function
            | Types.Row_extend (k, t, rest) -> (k, t) :: fields rest
            | _ -> []
          in
          let field (k, t) =
            match outside t with
            | None when k <> "tag" -> None
            | raw -> Some (p "%s: %s" (js_string k) (Option.value raw ~default:"false"))
          in
          (match List.filter_map field (fields row) with
          | [] -> None
          | raw -> Some (p "{ %s }" (String.concat ", " raw)))
      | _ -> None
    in
    (* What the platform has is read where the call runs, as reading it may fail:
       document.title is ["document", "title"] from globalThis. *)
    let reaching = function
      | { kind = Var n; _ } :: ({ kind = Vector path; span; _ } as v) :: rest as xs -> (
          match Hashtbl.find_opt imported (unversioned n) with
          | Some { spec = None; local; _ } ->
              let path = Ast.fresh span (Str local) :: path in
              "globalThis" :: args ({ v with kind = Vector path } :: rest)
          | _ -> args xs)
      | xs -> args xs
    in
    let js_value (x : expr) =
      match type_of x with
      | Some (Types.Con (k, [])) when unversioned k = "vastra.js/Value" -> expr env x
      | t -> (
          match Option.bind t outside with
          | Some raw -> (p "%s(%s, %s)" (native "encode") (go x) raw, call)
          | None -> (p "%s(%s)" (native "encode") (go x), call))
    in
    (* A function JavaScript's own map calls: what it hands back is settled there. *)
    let given f = if bounces env f then p "%s(%s)" (native "settled") (go f) else go f in
    let binary op prec = function
      | [ a; b ] -> (p "%s %s %s" (go ~level:prec a) op (go ~level:(prec + 1) b), prec)
      | _ -> fail ("arguments of " ^ n)
    in
    match (n, xs) with
    | "option/or", [ ({ kind = Read { target; path }; _ } as r); d ]
      when keys_then_index path <> None
           && (match type_of r with Some (Types.Con ("Option", [ t ])) -> t <> Types.unit | _ -> false) ->
        let keys, i = Option.get (keys_then_index path) in
        (p "%s%s[%s] ?? %s" (go ~level:call target) (members keys) (go i) (go ~level:(or_ + 1) d), ternary)
    | "option/or", [ { kind = Call { func = { kind = Var (("mod" | "quot") as op); _ }; args = [ a; ({ kind = Int k; _ } as b) ] }; _ }; _ ]
      when not (Z.equal k Z.zero) ->
        let r = range_of a in
        if Z.gt k Z.zero && if op = "mod" then r.lo >= 0. && safe r else int32 r then
          if op = "mod" then (p "%s %% %s" (go ~level:mul a) (go ~level:(mul + 1) b), mul)
          else (p "Math.floor(%s / %s)" (go ~level:mul a) (go ~level:(mul + 1) b), call)
        else
          let code = (p "%s(%s, %s)" (native (if op = "mod" then "remainder" else "quotient")) (go a) (go b), call) in
          Option.fold (fixed_type (type_of a)) ~none:code ~some:(fun fx -> wrapped fx code)
    (* A signed width's lowest number over -1 wraps, as -128 / -1 does in an I8. *)
    | "quot", [ a; b ] when (match fixed_type (type_of a) with Some fx -> Num.signed fx | None -> false) ->
        (p "%s(%s, %s, %d)" (native "quot-signed") (go a) (go b) (Num.bits (Option.get (fixed_type (type_of a)))), call)
    | "option/or", [ ({ kind = Call { func = { kind = Var "nth"; _ }; args = [ xs; i ] }; _ } as r); d ]
      when (match type_of r with Some (Types.Con ("Option", [ t ])) -> t <> Types.unit | _ -> false) ->
        (p "%s[%s] ?? %s" (go ~level:call xs) (go i) (go ~level:(or_ + 1) d), ternary)
    | ("inc" | "dec"), [ x ] when named (type_of x) = "Int" && safe ((if n = "inc" then plus else minus) (range_of x) (exact 1.)) ->
        (p "%s %s 1" (go ~level:add x) (if n = "inc" then "+" else "-"), add)
    | ("inc" | "dec"), [ x ] when named (type_of x) = "Int" -> (p "%s(%s, 1)" (native (if n = "inc" then "add" else "sub")) (go x), call)
    | ("inc" | "dec"), [ x ] when named (type_of x) = "Float" -> (p "%s %s 1" (go ~level:add x) (if n = "inc" then "+" else "-"), add)
    | _ when Hashtbl.mem generics n ->
        (layout (reach n (copy_for n f (Some xs)) ^ "(") (args xs) ")", call)
    | ("+" | "-"), [ a; b ] when fixed_of f <> None ->
        wrapped (Option.get (fixed_of f)) (p "%s %s %s" (go ~level:add a) n (go ~level:(add + 1) b), add)
    | "*", [ a; b ] when fixed_of f <> None ->
        let fx = Option.get (fixed_of f) in
        let product = (p "Math.imul(%s, %s)" (bits ~level:arrow a) (bits ~level:arrow b), call) in
        if fx = Num.I32 then product else wrapped fx product
    | ("bit/and" | "bit/or" | "bit/xor"), [ a; b ] when fixed_of f <> None ->
        let op, prec = match n with "bit/and" -> ("&", bitand) | "bit/or" -> ("|", bitor) | _ -> ("^", bitxor) in
        let code = (p "%s %s %s" (bits ~level:prec a) op (bits ~level:(prec + 1) b), prec) in
        (* A mask below 2^31 leaves no sign to undo. *)
        (match Option.get (fixed_of f) with
        | Num.U32 when not (n = "bit/and" && (small a || small b)) -> wrapped Num.U32 code
        | _ -> code)
    | "bit/not", [ a ] when fixed_of f <> None ->
        let fx = Option.get (fixed_of f) in
        let code = ("~" ^ bits ~level:unary a, unary) in
        if Num.signed fx then code else wrapped fx code
    | ("bit/shift-left" | "bit/shift-right"), [ a; { kind = Int k; _ } ] when fixed_of f <> None && Z.lt k (Z.of_int 32) && Z.geq k Z.zero ->
        let fx = Option.get (fixed_of f) in
        if n = "bit/shift-left" then wrapped fx (p "%s << %s" (bits ~level:shift a) (Z.to_string k), shift)
        else (p "%s %s %s" (bits ~level:shift a) (if Num.signed fx then ">>" else ">>>") (Z.to_string k), shift)
    (* By an amount known only when it runs: the width's bits kept, as in C. *)
    | ("bit/shift-left" | "bit/shift-right"), [ a; b ] when fixed_of f <> None ->
        let fx = Option.get (fixed_of f) in
        (p "%s(%s, %s, %d, %b, %b)" (native "shift-fixed") (go a) (go b) (Num.bits fx) (Num.signed fx) (n = "bit/shift-left"), call)
    | ("to-u8" | "to-u16" | "to-u32" | "to-i8" | "to-i16" | "to-i32"), [ x ] -> (
        let fx = match Num.of_name (String.uppercase_ascii (String.sub n 3 (String.length n - 3))) with Num.Fixed f -> f | _ -> assert false in
        match (x.kind, type_of x) with
        | (Int k | Hex k), _ -> (Z.to_string (Num.to_z fx (Num.of_z fx k)), atom)
        (* (floor v) of a name: the clamp written out, as a hot loop wants it. NaN
           and the infinities give 0, and floor stays within whole bounds. *)
        | Call { func = { kind = Var "floor"; _ }; args = [ ({ kind = Var _; _ } as v) ] }, _ ->
            let r = range_of v and lo, hi = Num.range fx and v = go ~level:atom v in
            let within = r.lo >= Z.to_float lo && not r.nan in
            let positive = Z.equal lo Z.zero && not within in
            let whole = p "Math.floor(%s)" v in
            let sign = if Ranges.maybe_zero r && not positive then " + 0" else "" in
            let floor = whole ^ sign in
            let past bound infinity = if Float.is_finite infinity then bound else p "(%s === %s ? 0 : %s)" v (js_float infinity) bound in
            let upper =
              if r.hi < Z.to_float hi then floor
              else p "%s >= %s ? %s : %s" v (Z.to_string hi) (past (Z.to_string hi) r.hi) floor
            in
            if positive then (p "%s > 0 ? %s : 0" v upper, ternary)
            else if within then
              (upper, if upper <> floor then ternary else if sign = "" then call else add)
            else (p "%s !== %s ? 0 : %s <= %s ? %s : %s" v v v (Z.to_string lo) (past (Z.to_string lo) r.lo) upper, ternary)
        | _, Some (Types.Con ("Float", [])) ->
            let lo, hi = Num.range fx in
            (p "%s(%s, %s, %s)" (native "clamp-whole") (go x) (Z.to_string lo) (Z.to_string hi), call)
        | _, t when fixed_type t <> None -> wrapped fx (go ~level:atom x, atom)
        | _ -> wrapped fx (p "%s(%s)" (native "low-bits") (go x), call))
    | "to-int", [ x ] when named (type_of x) = "Float" -> (
        (* A whole Float in range is its Int; | 0 also gives NaN as 0. *)
        let r = range_of x in
        let whole = match x.kind with Call { func = { kind = Var "floor"; _ }; _ } -> true | _ -> false in
        match () with
        | () when safe r && whole && not (Ranges.maybe_zero r) -> expr env x
        | () when int32 r -> (p "%s | 0" (go ~level:(bitor + 1) x), bitor)
        | () when safe r -> (p "Math.trunc(%s) + 0" (go x), add)
        | () -> (p "%s(%s)" (native "whole-part") (go x), call))
    | "to-int", [ x ] -> expr env x
    | "floor", [ x ] -> (p "Math.floor(%s)" (go x), call)
    | "abs", [ x ] when named (type_of x) = "Float" -> (p "Math.abs(%s)" (go x), call)
    | "abs", [ x ] -> (
        let code = (p "%s(%s)" (native "abs") (go x), call) in
        match fixed_type (type_of x) with Some fx when Num.signed fx -> wrapped fx code | _ -> code)
    | ("min" | "max"), [ a; b ]
      when (named (type_of a) = "Float" && not ((range_of a).nan || (range_of b).nan)) || (safe (range_of a) && safe (range_of b)) ->
        (p "Math.%s(%s, %s)" n (go a) (go b), call)
    | ("min" | "max"), [ a; b ] ->
        let which = if named (type_of a) = "Float" then n ^ "-float" else if n = "min" then "least" else "most" in
        (p "%s(%s, %s)" (native which) (go a) (go b), call)
    | "string/hex", [ x ] when fixed_type (type_of x) <> None ->
        (p "%s(%s, %d)" (native "hex") (go x) (Num.bits (Option.get (fixed_type (type_of x)))), call)
    | ("+" | "-" | "*"), [ a; b ] when on_ints f ->
        let ra = range_of a and rb = range_of b in
        let r = match n with "+" -> plus ra rb | "-" -> minus ra rb | _ -> times ra rb in
        if safe ra && safe rb && safe r then
          let code = binary n (precedence n) xs in
          let square = match (a.kind, b.kind) with Var a, Var b -> a = b | _ -> false in
          if n = "*" && Ranges.minus_zero ra rb && not square then
            (p "%s + 0" (paren add code), add)
          else code
        else (p "%s(%s, %s)" (native (int_op n)) (go a) (go b), call)
    | "/", [ a; b ]
      when Ranges.maybe_zero (range_of a) && Ranges.maybe_zero (range_of b) ->
        (p "%s(%s, %s)" (native "divide") (go a) (go b), call)
    | ("+" | "-" | "*" | "/" | "<" | ">" | "<=" | ">="), _ -> binary (Option.get (operator n)) (precedence n) xs
    | "string-append", [ a; b ] -> (p "%s + %s" (go ~level:add a) (go ~level:add b), add)
    | ("=" | "not="), [ a; b ]
      when is_literal a || is_literal b
           || List.mem (named (type_of a)) [ "Int"; "Float"; "String"; "Bool"; "Unit" ]
           || fixed_type (type_of a) <> None ->
        binary (if n = "=" then "===" else "!==") eq xs
    | "=", [ a; b ] -> (p "%s(%s, %s)" (native "equal") (go a) (go b), call)
    | "not=", _ -> (p "!%s" (paren unary (native_call env "=" f xs)), unary)
    | "macro/negate", [ x ] -> (
        (* --x would be a decrement; a fixed width wraps, as -(-128) does in an I8. *)
        let v = go ~level:unary x in
        let negated = ((if String.starts_with ~prefix:"-" v then p "-(%s)" v else "-" ^ v), unary) in
        let r = range_of x in
        match fixed_type (type_of x) with
        | Some fx -> wrapped fx negated
        | None when named (type_of x) <> "Int" || not (Ranges.maybe_zero r) -> negated
        | None when safe r -> (p "0 - %s" (go ~level:(add + 1) x), add)
        | None -> (p "%s(0, %s)" (native "sub") (go x), call))
    | "not", [ x ] -> ("!" ^ go ~level:unary x, unary)
    | "to-float", [ x ] when safe (range_of x) || fixed_type (type_of x) <> None -> expr env x
    | "to-float", [ x ] -> (p "Number(%s)" (go x), call)
    | "to-string", [ x ] when named (type_of x) = "String" -> expr env x
    | "to-string", [ x ] ->
        (shown ~quoted:false (type_of x) (go x), call)
    | "pr-str", [ x ] -> (shown ~quoted:true (type_of x) (go x), call)
    | "vastra.json/encode", [ x ] ->
        (shown ~json:true ~quoted:true (type_of x) (go x), call)
    | "count", [ xs ] -> (p "%s.length" (go ~level:call xs), call)
    | "empty?", [ xs ] -> (p "%s.length === 0" (go ~level:call xs), eq)
    (* par/ gives what map and filter give; here its parts run one after another. *)
    (* Floats or fixed-width numbers may be in a typed array, whose map gives
       one of its own kind. *)
    | ("map" | "par/map"), [ f; xs ] when typed_array (element (type_of xs)) <> None ->
        (layout (p "Array.from(%s, " (go xs)) [ given f ] ")", call)
    | ("map" | "par/map"), [ f; xs ] -> (layout (go ~level:call xs ^ ".map(") [ given f ] ")", call)
    | ("filter" | "par/filter"), [ f; xs ] -> (layout (go ~level:call xs ^ ".filter(") [ given f ] ")", call)
    | "reduce", [ f; init; xs ] -> (layout (go ~level:call xs ^ ".reduce(") [ given f; go init ] ")", call)
    | "string/fixed", [ x; { kind = Int d; _ } ] -> (p "%s.toFixed(%s)" (go ~level:call x) (Z.to_string d), call)
    | "string/trim", [ x ] -> (p "%s(%s)" (native "string/trim") (go x), call)
    | "sqrt", [ x ] -> (p "Math.sqrt(%s)" (go x), call)

    | "vastra.http/decoded*", [ task ]
      when match f.typed with Told_type _ -> false | _ -> true ->
        expr env task
    (* What JavaScript gives back is decoded by the type on its let, if any. *)
    | ( "vastra.js/read*" | "vastra.js/call*" | "vastra.js/new*" | "vastra.http/decoded*"
      | "vastra.json/decode" | "vastra.js/decode" ), _ ->
        let shape = match f.typed with Told_type s -> shape_js s | _ -> "null" in
        (layout (value_of n ^ "(") (shape :: reaching xs) ")", call)
    | "vastra.http/fields*", [ x ] ->
        let row = match type_of x with Some (Types.Record row) -> row | _ -> Row_empty in
        let rec text t v =
          match t with
          | Types.Con ("Option", [ t ]) ->
              p "%s.tag === \"None\" ? null : %s" v (text t (v ^ "[0]"))
          | t -> shown ~quoted:false (Some t) v
        in
        let show (k, t) = p "%s: (v) => %s" (key k) (text t "v") in
        let shows = String.concat ", " (List.map show (Types.fields row)) in
        (p "%s(%s, { %s })" (value_of n) (go x) shows, call)
    | "vastra.js/value", [ x ] -> js_value x
    | "vastra.js/to-json", [ x ] -> (p "%s(%s)" (native "json") (go x), call)
    | "vastra.js/set*", _ -> (layout (value_of n ^ "(") (reaching xs) ")", call)
    | "vastra.js/reply", [ x ] -> (
        match type_of x with
        | Some (Con ("Task", _)) -> (p "%s(%s)" (native "tail") (go x), call)
        | _ -> (p "[%s]" (fst (js_value x)), atom))
    | "#settled", [ f ] -> (p "%s(%s)" (native "settled") (go f), call)
    | "#spare", [ b ] -> (p "%s(%s)" (native "spare") (go b), call)
    | "repeat", [ n; x ] -> (p "new Array(Math.max(0, %s)).fill(%s)" (go n) (go x), call)
    (* A buffer of Floats or of fixed-width numbers is a typed array. *)
    | "buffer", [ v ] -> (
        match (typed_array (element (type_of v)), v.kind) with
        | None, _ -> expr env v
        | Some t, Call { func = { kind = Var "repeat"; _ }; args = [ n; x ] } ->
            (p "new %s(Math.max(0, %s)).fill(%s)" t (go n) (go x), call)
        | Some t, Copy { value; _ } ->
            (p "%s(%s, %s)" (native "copied-typed") (go value) t, call)
        | Some t, _ -> (p "%s(%s, %s)" (native "as-typed") (go v) t, call))
    | "vastra.html/child", [ ({ kind = Call { func = { kind = Var ("vastra.html/text" | "vastra.html/element"); _ }; _ }; _ } as x) ] ->
        ("[" ^ go x ^ "]", atom)
    | "vector/concat", [ a; b ] ->
        let rec spread (e : expr) =
          match e.kind with
          | Vector xs -> List.map go xs
          | Call { func = { kind = Var "vector/concat"; _ }; args = [ a; b ] } -> spread a @ spread b
          | Call { func = { kind = Var "vastra.html/child"; _ }; args = [ ({ kind = Call { func = { kind = Var ("vastra.html/text" | "vastra.html/element"); _ }; _ }; _ } as x) ] } -> [ go x ]
          | _ -> [ "..." ^ go ~level:call e ]
        in
        (layout "[" (spread a @ spread b) "]", atom)
    | "vastra.console/print", [ x ] -> (p "console.log(%s)" (go x), call)
    | _ -> (layout (value_of n ^ "(") (args xs) ")", call)
  and int_op = function "+" -> "add" | "-" -> "sub" | _ -> "mul"
  and operator = function
    | ("+" | "-" | "*" | "/" | "<" | ">" | "<=" | ">=") as op -> Some op
    | _ -> None
  and precedence = function "*" | "/" -> mul | "+" | "-" -> add | _ -> rel
  (* A value as text, by its type, as vastra run writes it: at run time 5 and
     5.0 are the same number. [names]: constructors as the program's file wrote
     them, as --show writes them; else unqualified, as to-string does. [json]: as
     JSON. *)
  and shown ?(names = false) ?(json = false) ~quoted t code =
    let apply f code =
      match f with
      | "String" -> p "String(%s)" code
      | f when String.starts_with ~prefix:"(" f -> p "(%s)(%s)" f code
      | f -> p "%s(%s)" f code
    in
    let rec show ?(quoted = quoted) t =
      match t with
      | Some (Types.Con (("Int" | "Bool"), [])) -> "String"
      (* An error of several types is shown as what it is. *)
      | Some (Types.Con ("macro/Errors", [ t; others ])) ->
          let part t = apply (show ~quoted (Some t)) "e[0]" in
          p "(e) => e.tag === \"OneError\" ? %s : %s" (part t) (part others)
      | Some t when fixed_type (Some t) <> None -> "String"
      | Some (Types.Con ("Float", [])) ->
          native (if json then "json-number" else "show-float")
      | Some (Types.Con ("String", []) as t) -> if quoted then with_quotes t else "String"
      | Some (Types.Con ("Unit", [])) -> "() => \"unit\""
      | Some (Types.Con ("Task", _)) -> "() => \"#<task>\""
      | Some (Types.Con ("Running", [])) -> "() => \"#<running>\""
      | Some (Types.Con ("Form", [])) -> "(f) => \"'\" + f"
      | Some (Types.Fun _) -> "() => \"#<fn>\""
      | Some (Types.Con (("Vector" | "Buffer"), [ a ])) ->
          p "(xs) => \"[\" + Array.from(xs, %s).join(%s) + \"]\"" (with_quotes a)
            (js_string (if json then "," else " "))
      | Some (Types.Record row) -> "(r) => " ^ record row "r"
      | Some (Types.Con (k, args) as t)
        when match Infer.Env.find_opt k s.state.env.types with
             | Some d -> d.ctors <> [] || d.holds_itself
             | None -> false ->
          helper k args t
      (* A function isn't told a type it compares: that is a number or a String. *)
      | Some (Types.Var _ | Types.Gen _) when json -> native "json-plain"
      (* Nor what a call that acts gives, at the types it is used at. *)
      | Some (Types.Var _ | Types.Gen _ | Types.Unknown _) ->
          native (if quoted then "show-plain" else "text-plain")
      | Some t -> fail ("printing a " ^ Types.show_with (Types.namer ()) t)
      | None -> fail "printing a value of a type the printer does not know"
    and with_quotes = function
      | Types.Con ("String", []) -> if json then "JSON.stringify" else native "quote"
      | t -> show ~quoted:true (Some t)
    and record row v =
      let field (k, t) = p "%s: %s" (key k) (with_quotes t) in
      let fields = String.concat ", " (List.map field (Types.fields row)) in
      p "%s(%s, { %s })" (native (if json then "json-record" else "show-record")) v fields
    (* A value that may hold more of its type: a constructed one, as (Some "Ana") or
       None, or a named map that holds itself. *)
    and helper k args t =
      let ours = !mine and shown = Types.show_with (Types.namer ()) t in
      let id = (ours, names, json, shown) in
      match Hashtbl.find_opt show_helpers id with
      | Some js -> js
      | None ->
          let does = if json then "write" else "show" in
          let named () =
            let k = String.capitalize_ascii (property (tag k)) in
            (* For --live, as a library function's copy is named. *)
            if !live_page && not ours then p "%s%s_%s" does k (digest shown)
            else p "%s%s%d" does k (Hashtbl.length show_helpers)
          in
          let js = if !compact then fresh () else named () in
          Hashtbl.add show_helpers id js;
          let d = Infer.Env.find k s.state.env.types in
          let case (c, fields) =
            let word = js_string (if names then written_as c else tag c) in
            let test = p "if (v.tag === %s) return " (js_string (tag c)) in
            match fields with
            (* JSON's null is None, or a Json's own; what holds a value is that value. *)
            | [] when json ->
                let word = List.assoc_opt c d.words in
                let word = Option.map (fun w -> Json.encode (Value.Str w)) word in
                test ^ js_string (Option.value word ~default:"null") ^ ";"
            | [ Types.Con (_, [ Record row ]) ]
              when json && unversioned c = "vastra.json/JObject" ->
                let value = with_quotes (List.assoc "value" (Types.fields row)) in
                p "%s\"{\" + v[0].map((e) => %s + \":\" + %s).join(\",\") + \"}\";" test
                  "JSON.stringify(e.key)" (apply value "e.value")
            | [ t ] when json -> test ^ apply (with_quotes (given args t)) "v[0]" ^ ";"
            | [] -> test ^ word ^ ";"
            | _ ->
                let each = List.mapi (fun i t -> apply (with_quotes (given args t)) (p "v[%d]" i)) fields in
                p "%s\"(\" + %s + \" \" + %s + \")\";" test word (String.concat " + \" \" + " each)
          in
          (* Made before it is added: making it can add the helpers it calls. *)
          let lines =
            match Option.map (given args) d.shape with
            | Some (Types.Record row) -> [ p "return %s;" (record row "v") ]
            | _ -> List.map case d.ctors
          in
          let code = p "function %s(v) {\n%s\n}" js (block lines) in
          if ours then helper_code := code :: !helper_code
          else pieces := (false, Never, fun () -> code) :: !pieces;
          js
    in
    apply (show t) code
  (* A global as a value: a native comes from the runtime. *)
  and value_of n =
    match List.find_opt (fun (top, _, _) -> match top with Native { name; _ } -> name.name = n | _ -> false) entries with
    | Some _ -> native n
    | None -> global n
  (* [e] as statements; its value goes to [ret]. In a task, [e] is a task,
     run, and its result goes to [ret]. *)
  and stmts ?(task = false) ?(back = false) ?tail ?scalar env (e : expr) ret =
    let more = stmts ~task ~back ?tail ?scalar in
    let goes_back (e : expr) = back && List.exists (may_bounce env) (last_calls e) in
    let looping = match tail with Some (self, _) -> tail_calls self e | None -> false in
    match e.kind with
    | Let { bindings; body; how } ->
        let rec go env lines = function
          | [] -> lines @ more env body ret
          | ((b : binding), (v : expr)) :: later -> (
              match (v.kind, how) with
              | Fn l, Recursive ->
                  let env, js = bind env b.name in
                  go env (lines @ [ function_ ~env ~self:b.name js l ~task:false ]) later
              | _ when b.name = "_" -> go env (lines @ [ fst (expr env v) ^ ";" ]) later
              | _ when (match chain_in_place v with Some ({ kind = Var base; _ }, _) -> base = b.name && List.mem_assoc base env | _ -> false) ->
                  let q = List.assoc b.name env in
                  go env (lines @ writes_into env q (snd (Option.get (chain_in_place v)))) later
              | _ when inlinable env v ->
                  let env, ls = inline_into env b.name v (Some (List.map snd later @ [ body ])) in
                  go env (lines @ ls) later
              | Record fs, _
                when List.for_all
                       (fun e -> (not (rebinds b.name e)) && fields_only b.name (List.map fst fs) e)
                       (List.map snd later @ [ body ]) ->
                  let values = List.map (fun (k, v) -> (k, fst (expr env v))) fs in
                  let env, vars = fields env b.name (List.map fst fs) in
                  go env (lines @ List.map (fun (k, js) -> p "const %s = %s;" js (List.assoc k values)) vars) later
              | (If _ | Match _), _ when (not task) && not (one_expression env v) ->
                  let env, ls = branch_into env b.name v (List.map snd later @ [ body ]) in
                  go env (lines @ ls) later
              | _ ->
                  let code = fst (expr env v) in
                  let env, js = bind env b.name in
                  go env (lines @ [ p "const %s = %s;" js code ]) later)
        in
        go env [] bindings
    | Par_let { bindings; body } -> more env { e with kind = Let { bindings; body; how = Names } } ret
    | If { condition; then_branch; else_branch } when task || looping || scalar <> None || inlines env e || not (simple e) || goes_back e ->
        let rec chain (c : expr) t (f : expr) =
          p "if (%s) {\n%s\n}" (fst (expr env c)) (block (more env t ret))
          ^
          match f.kind with
          | If { condition; then_branch; else_branch }
            when task || scalar <> None || inlines env f || not (simple f) || goes_back f
                 || (match tail with Some (self, _) -> tail_calls self f | None -> false) ->
              " else " ^ chain condition then_branch else_branch
          | _ -> p " else {\n%s\n}" (block (more env f ret))
        in
        [ chain condition then_branch else_branch ]
    | Match { scrutinee; clauses } ->
        let lines, it =
          match scrutinee.kind with
          | Var n when List.mem_assoc n env -> ([], List.assoc n env)
          | _ ->
              let _, js = bind env "value" in
              ([ p "const %s = %s;" js (fst (expr env scrutinee)) ], js)
        in
        (* The checker proved the clauses cover every case: the last needs no
           test. A clause that does not leave has the rest after else. *)
        let rec from = function
          | [] -> []
          | (pat, body) :: rest ->
              let tests, names = pattern it pat in
              let env, binds = List.fold_left (fun (env, ls) (n, access) -> let env, js = bind env n in (env, ls @ [ p "const %s = %s;" js access ])) (env, []) names in
              let inner = binds @ more env body ret in
              if rest = [] || tests = [] then inner
              else
                let test = p "if (%s) {\n%s\n}" (String.concat " && " tests) (block inner) in
                if leaves inner then test :: from rest else [ test ^ p " else {\n%s\n}" (block (from rest)) ]
        in
        lines @ from clauses
    (* A generator runs nothing until its task does. *)
    | Call _ when task && Ast.delayed e <> None ->
        let body = Option.get (Ast.delayed e) in
        if Ast.reruns body then
          let env, once = bind env "#once" in
          p "const %s = %s();" once (native "once") :: more env body ret
        else more env body ret
    | Call { func = { kind = Var "task/and-then"; _ }; args = [ t; { kind = Fn { params = [ x ]; body = { kind = Call { func = { kind = Var "task/succeed"; _ }; args = [ { kind = Var y; _ } ] }; _ }; _ }; _ } ] }
      when task && x.name = y ->
        more env t ret
    (* A first task that waits more than once, as a do's lines, is printed here. *)
    | Call
        { func = { kind = Var "task/and-then"; _ };
          args = [ { kind = Call { func = { kind = Var "task/and-then"; _ }; _ }; _ } as t; { kind = Fn { params = [ x ]; body; _ }; _ } ] }
      when task ->
        let after, js = bind env x.name in
        (p "let %s;" js :: stmts ~task env t (fun v -> [ p "%s = %s;" js v ])) @ more after body ret
    | Call { func = { kind = Var "task/and-then"; _ }; args = [ t; { kind = Fn { params = [ x ]; body; _ }; _ } ] } when task ->
        let code = run env t in
        let env, js = bind env x.name in
        p "const %s = %s;" js code :: more env body ret
    | Call { func = { kind = Var "task/succeed"; _ }; args = [ v ] } when task -> ret (fst (expr env v))
    | Task_of x when task && not (at_once x) -> more env x ret
    | Set { target = { kind = Var _; _ } as target; path = [ At _ ] as path; value }
      when chain_in_place e = None && in_place e && element (type_of target) <> None
           && not (brief (fst (expr env value))) ->
        let env, js = bind env "#value" in
        p "const %s = %s;" js (fst (expr env value))
        :: more env { e with kind = Set { target; path; value = { value with kind = Var "#value" } } } ret
    | Change _ -> (fst (expr env e) ^ ";") :: ret "undefined"
    | Call { func = { kind = Var n; _ }; args }
      when (match tail with Some (self, params) -> n = self && List.length args = List.length params | None -> false)
           && not (List.mem_assoc n env) ->
        again env args (snd (Option.get tail))
    | Record fs when scalar <> None ->
        let vars, label = Option.get scalar in
        List.map (fun (k, v) -> p "%s = %s;" (List.assoc k vars) (fst (expr env v))) fs
        @ Option.fold label ~none:[] ~some:(fun l -> [ p "break %s;" l ])
    | Call { func = { kind = Var f; _ }; _ } when (not task) && inlinable env e ->
        loop env e (fun v -> let ls = ret v in if leaves ls then ls else ls @ [ p "break %s;" (def_name f) ])
    | Call _ when back && not task ->
        tail_call := true;
        ret (fst (expr env e))
    | _ when task -> ret (run env e)
    | _ -> ret (fst (expr env e))
  (* Whether statements [ls] end by leaving: the last one's first word is
     return, break or continue, so returned = x; doesn't. *)
  and leaves ls =
    match List.rev ls with
    | l :: _ -> (match tokens l with ("return" | "break" | "continue") :: _ -> true | _ -> false)
    | [] -> false
  (* Loop [call], printed here: its result in [x], or in its fields when the
     code after, [rest], reads only them. *)
  and inline_into env x (call : expr) rest =
    let f = match call.kind with Call { func = { kind = Var f; _ }; _ } -> f | _ -> assert false in
    let l = Hashtbl.find loops f in
    match (rest, record_keys (exits f l.body)) with
    | Some rest, Some keys when List.for_all (fun e -> (not (rebinds x e)) && fields_only x keys e) rest ->
        let env', vars = fields env x keys in
        (env', p "let %s;" (String.concat ", " (List.map snd vars)) :: loop env call ~scalar:(vars, Some (def_name f)) (fun _ -> fail "a loop's record"))
    | _ ->
        let env', js = bind env x in
        (env', p "let %s;" js :: loop env call (fun v -> [ p "%s = %s;" js v; p "break %s;" (def_name f) ]))
  (* [v], a value that branches, as statements: its result in [x], or in its
     fields when the code after, [rest], reads only them. *)
  and branch_into env x (v : expr) rest =
    match record_keys (exits "" v) with
    | Some keys when List.for_all (fun e -> (not (rebinds x e)) && fields_only x keys e) rest ->
        let env', vars = fields env x keys in
        (env', p "let %s;" (String.concat ", " (List.map snd vars)) :: stmts ~scalar:(vars, None) env v (fun _ -> fail "a branch's map"))
    | _ ->
        let env', js = bind env x in
        (env', p "let %s;" js :: stmts env v (fun r -> [ p "%s = %s;" js r ]))
  (* A variable for each of [keys] of [x], which is then those variables. *)
  and fields env x keys =
    let env, vars = List.fold_left (fun (env, vs) k -> let env, js = bind env (x ^ "-" ^ k) in (env, vs @ [ (k, js) ])) (env, []) keys in
    let env, js = bind env x in
    Hashtbl.replace scalars js vars;
    (env, vars)
  (* Loop [f] where it is called with [args]. An argument that is a name the
     loop never changes is used as it is; the others start its variables. *)
  and loop env (call : expr) ?scalar ret =
    let func, f, args = match call.kind with Call { func = { kind = Var f; _ } as func; args } -> (func, f, args) | _ -> assert false in
    let l = Hashtbl.find loops f in
    let calls = self_args f l.body in
    let kept i (b : binding) =
      (not (rebinds b.name l.body)) && List.for_all (fun xs -> match (List.nth xs i : expr).kind with Var n -> n = b.name | _ -> false) calls
    in
    let inner, starts =
      List.fold_left
        (fun (inner, starts) (i, ((b : binding), (a : expr))) ->
          let v = fst (expr env a) in
          match a.kind with
          | Var n when List.mem_assoc n env && kept i b -> ((b.name, v) :: inner, starts)
          | _ -> let inner, js = bind inner b.name in (inner, starts @ [ p "%s = %s" js v ]))
        ([], []) (List.mapi (fun i x -> (i, x)) (List.combine l.params args))
    in
    let params = List.map (fun (b : binding) -> List.assoc b.name inner) l.params in
    (* A generic loop is printed for the types of this call. *)
    let saved = !copying in
    if Hashtbl.mem generics f then copying := subst_for f func (Some args);
    let printed =
      versioned f l params inner (fun () ->
          p "%s: for (;;) {\n%s\n}" (def_name f) (block (stmts ~tail:(f, params) ?scalar inner l.body ret)))
    in
    copying := saved;
    (match starts with
    | [] -> []
    | _ when String.length (String.concat ", " starts) <= 72 -> [ p "let %s;" (String.concat ", " starts) ]
    | _ -> List.map (p "let %s;") starts)
    @ [ printed ]
  (* Loop [self], as [print] writes it, twice when [guards] finds vectors it
     writes into in place at known indices: once without a test at each write,
     for when they are long enough, as one test before finds. *)
  and versioned self (l : lambda) params env print =
    let rec loops_inside (e : expr) =
      (inlinable env e && match e.kind with Call { func = { kind = Var g; _ }; _ } -> g <> self | _ -> true)
      || List.exists loops_inside (Ast.children e)
    in
    match if loops_inside l.body then [] else guards self l params with
    | [] -> print ()
    | checks ->
        let names = Hashtbl.copy !taken and saved = !unguarded in
        unguarded := List.map fst checks @ saved;
        let fast = print () in
        unguarded := saved;
        taken := names;
        let test = String.concat " && " (List.map (fun (b, hi) -> p "%s.length > %.0f" b hi) checks) in
        p "if (%s) {\n%s\n} else {\n%s\n}" test (block [ fast ]) (block [ print () ])
  (* A call to itself at the end: its parameters take the new values, and the
     loop goes round again. Each value is computed before any changes. *)
  and again env args params =
    (* A loop as an argument runs first, into a variable named after the parameter. *)
    let lifted, env, args =
      List.fold_left
        (fun (ls, env, acc) ((a : expr), q) ->
          if inlinable env a then
            let env, more = inline_into env ("#" ^ q) a None in
            (ls @ more, env, acc @ [ { a with kind = Var ("#" ^ q) } ])
          else (ls, env, acc @ [ a ]))
        ([], env, []) (List.combine args params)
    in
    lifted @ again_ env args params
  and again_ env args params =
    (* The first argument, writes in place into what its own parameter holds:
       statements. *)
    let first, args, params =
      match (args, params) with
      | ({ kind = Set _; _ } as a) :: rest, q :: qs -> (
          match chain_in_place a with
          | Some ({ kind = Var v; _ }, steps) when List.assoc_opt v env = Some q -> (writes_into env q steps, rest, qs)
          | None -> (
              match a.kind with
              | Set { target = { kind = Var v; _ } as target; path = [ At _ ] as path; value }
                when List.assoc_opt v env = Some q && in_place a && element (type_of target) <> None ->
                  (writes_into env q [ (path, value) ], rest, qs)
              | _ -> ([], args, params))
          | _ -> ([], args, params))
      | _ -> ([], args, params)
    in
    first @
    let values = List.map (fun a -> fst (expr env a)) args in
    let changed = List.filter (fun (q, v) -> q <> v) (List.combine params values) in
    (* In an order where no value reads a parameter already changed, directly. *)
    let mentions v q = Str.string_match (Str.regexp (".*\\b" ^ Str.quote q ^ "\\b")) v 0 in
    let direct order =
      let rec ok done_ = function
        | [] -> true
        | (q, v) :: rest -> List.for_all (fun d -> not (mentions v d)) done_ && ok (q :: done_) rest
      in
      ok [] order
    in
    (match changed with
    | [] -> []
    | _ when direct changed -> List.map (fun (q, v) -> p "%s = %s;" q v) changed
    | _ when direct (List.rev changed) -> List.map (fun (q, v) -> p "%s = %s;" q v) (List.rev changed)
    | _ ->
        let next = List.map (fun (q, v) -> (q, snd (bind env (q ^ "-next")), v)) changed in
        p "const %s;" (String.concat ", " (List.map (fun (_, t, v) -> p "%s = %s" t v) next))
        :: List.map (fun (q, t, _) -> p "%s = %s;" q t) next)
    @ [ "continue;" ]
  (* Runs a task: a call to what gives one, or a task value, yielded to the
     runtime, which runs it. A task value is a function that gives the task. *)
  and run env (e : expr) =
    match e.kind with
    | Task_of x when at_once x ->
        let made = run env x in
        p "yield %s(%s)" (native "at-once") (String.sub made 6 (String.length made - 6))
    | Task_of x -> run env x
    | Call { func = { kind = Var "task/succeed"; _ }; args = [ v ] } -> fst (expr env v)
    | Call { func = { kind = Var ("vastra.console/print" as n); _ } as f; args } -> fst (native_call env n f args)
    | Call { func = { kind = Var n; _ } as f; args } when gives_task n && not (List.mem_assoc n env) ->
        "yield " ^ fst (native_call env n f args)
    | _ -> p "yield %s()" (paren call (expr env e))
  and function_ ~env ?(task = false) ?self js (l : lambda) =
    in_function (fun () ->
        let env, params = List.fold_left (fun (env, ps) (b : binding) -> let env, js = bind env b.name in (env, ps @ [ js ])) (env, []) l.params in
        let body =
          match self with
          (* JavaScript has no tail calls: a function that calls itself at the end
             is a loop, so it never runs out of stack where Vastra does not. *)
          | Some n when (not task) && tail_calls n l.body ->
              (* A closure made in one round keeps that round's values. *)
              let env, aliases =
                if not (closes l.body) then (env, [])
                else
                  List.fold_left2
                    (fun (env, ls) (b : binding) q -> let env, a = bind env b.name in (env, ls @ [ p "const %s = %s;" a q ]))
                    (env, []) l.params params
              in
              let loop () = p "for (;;) {\n%s\n}" (block (aliases @ stmts ~back:true ~tail:(n, params) env l.body returns)) in
              block [ versioned n l params env loop ]
          | _ -> block (ending (stmts ~task ~back:(not task) env l.body returns))
        in
        let star = if task then "*" else "" and params = String.concat ", " params in
        if String.starts_with ~prefix:"$." js then
          p "%s = function%s %s(%s) {\n%s\n};" js star (String.sub js 2 (String.length js - 2)) params body
        else p "function%s %s(%s) {\n%s\n}" star js params body)
  and pattern it (pat : pattern) =
    let sub i ps access =
      List.fold_left (fun (ts, ns) (i, q) -> let t, n = pattern (access i) q in (ts @ t, ns @ n)) ([], []) (List.mapi (fun j q -> (i + j, q)) ps)
    in
    match pat.pat with
    | PWild -> ([], [])
    | PVar _ when pat.takes <> None -> fail "a match on a type not known here"
    | PVar n -> ([], [ (n, it) ])
    | PInt n when Z.numbits n <= 53 -> ([ p "%s === %s" it (whole n) ], [])
    (* A Float is never a BigInt. *)
    | PInt n ->
        ([ p "(%s === %s || %s === %s)" it (whole n) it (js_float (Z.to_float n)) ], [])
    | PFloat f -> ([ p "%s === %s" it (js_float f) ], [])
    | PStr s -> ([ p "%s === %s" it (js_string s) ], [])
    | PBool b -> ([ (if b then it else "!" ^ it) ], [])
    | PCtor (n, ps) ->
        let t, ns = sub 0 ps (fun i -> p "%s[%d]" it i) in
        (p "%s.tag === %s" it (js_string (tag n)) :: t, ns)
    | PVector ps ->
        let t, ns = sub 0 ps (fun i -> p "%s[%d]" it i) in
        (p "%s.length === %d" it (List.length ps) :: t, ns)
    | PMap _ -> assert false
  in
  let show_value = shown in
  (* The program waits at its top, or sends: its code is a task the runtime
     runs, so the file also loads as a plain script. Imports stay outside it. *)
  let top_awaits = ref false and import_lines = ref [] and specs = ref [] in
  let constructors = ref [] in
  let made = Hashtbl.create 8 and again = ref Never in
  let line s = pieces := (!mine, !again, fun () -> s) :: !pieces in
  let at = ref 0 and typed_ctors = ref [] and copied = ref [] in
  List.iter2
    (fun ours (top, outcome, shown) ->
      mine := ours;
      again :=
        (match top with
        | _ when !at >= now -> Typed
        | _ when !at >= before -> Before
        | Def { name; value = { kind = Fn _; _ }; _ }
          when Hashtbl.find_opt how name.name <> Some Compile.Cell ->
            Always
        | Def { name; _ } -> When name.name
        | On _ | View _ -> Always
        | _ -> Never);
      incr at;
      (match top with
      | Def { name; value = { kind = Run task; _ }; _ } ->
          top_awaits := true;
          (* _ is given a name of its own each time it drops a value. *)
          let n =
            if unversioned name.name = "_" || String.ends_with ~suffix:"/_" name.name then
              fresh ()
            else global name.name
          in
          (* A name set! changes is a let. *)
          let kind = if Hashtbl.find_opt how name.name = Some Compile.Cell then "let" else "const" in
          let lines = stmts ~task:true [] task (fun v -> [ p "%s = %s;" n v ]) in
          (* A name given its value inside branches is declared before them. *)
          List.iter line
            (match List.rev lines with
            | _ when String.starts_with ~prefix:"$." n -> lines
            | last :: before when String.starts_with ~prefix:(n ^ " = ") last ->
                List.rev ((kind ^ " " ^ last) :: before)
            | _ -> p "let %s;" n :: lines)
      | Def { name; _ } when not ((!live_page && Hashtbl.mem own name.name) || used name.name) -> ()
      | Def { name; _ } when Hashtbl.mem generics name.name ->
          let copies () =
            String.concat "\n" (List.rev (Hashtbl.find_all made name.name))
          in
          if !mine then copied := copies :: !copied;
          pieces := (!mine, !again, copies) :: !pieces
      | Def { name; value = { kind = Fn l; _ }; _ } when Hashtbl.find_opt how name.name <> Some Compile.Cell ->
          let n = name.name in
          let text = function_ ~env:[] ~task:(gives_task n) ~self:n (if Hashtbl.mem loops n then def_name n else global n) l in
          let text () =
            if Hashtbl.mem loops n && not (Hashtbl.mem needed n) then "" else text
          in
          pieces := (!mine, !again, text) :: !pieces
      | Def { name; value; _ } ->
          let kw = if Hashtbl.find_opt how name.name = Some Compile.Cell then "let" else "const" in
          let js = global name.name in
          let code =
            match Hashtbl.find_opt columns name.name with
            | Some array -> p "%s %s = %s.from(%s);" kw js array (fst (expr [] value))
            | None -> declare kw js (fst (expr [] value))
          in
          pieces := (!mine, !again, fun () -> code) :: !pieces
      | Type { ctors; _ } ->
          List.iter
            (fun (c : Ast.ctor) ->
              let js = if !mine then own_js c.ctor_name else camel (tag c.ctor_name) in
              let t = js_string (tag c.ctor_name) and ours = !mine in
              constructors :=
                ( !mine,
                  js,
                  (fun () -> (ours && !live_page) || used c.ctor_name || Hashtbl.mem in_shapes c.ctor_name),
                  if c.fields = [] then
                    match c.word with
                    | Some w -> declare "const" js (p "{ tag: %s, word: %s }" t (js_string w))
                    | None -> declare "const" js (p "{ tag: %s }" t)
                  else
                    let names = List.mapi (fun i _ -> String.make 1 (Char.chr (97 + i))) c.fields in
                    declare "const" js
                      (p "(%s) => ({ tag: %s, %s })" (String.concat ", " names) t
                         (String.concat ", " (List.mapi (fun i a -> p "%d: %s" i a) names))) )
                :: !constructors)
            ctors;
          if !again = Typed then
            let made = List.filteri (fun i _ -> i < List.length ctors) !constructors in
            typed_ctors := made @ !typed_ctors
      | Expr e when !again = Typed -> (
          (* A function known by name shows it; any other, #<fn>. *)
          let ty = match outcome with Session.Evaluated { ty; _ } -> ty | _ -> "" in
          let fn = is_fn ty in
          let as_shown t v =
            match e.kind with
            | Keyword k -> js_string (":" ^ k)
            | Var n when fn -> js_string ("#<fn " ^ written_as n ^ ">")
            | _ when fn -> js_string "#<fn>"
            | _ -> show_value ~names:true ~quoted:true t v
          in
          let given t v =
            [ p "results.push(%s);" v; p "shown.push(%s);" (as_shown t "results.at(-1)") ]
          in
          match e.kind with
          | Run task -> List.iter line (stmts ~task:true [] task (given (type_of e)))
          | _ -> List.iter line (stmts [] e (given (type_of e))))
      (* An expression typed before gave its value then, and defines nothing. *)
      | Expr _ when !again = Before -> ()
      | Expr e when shown && show ->
          let ty = match outcome with Session.Evaluated { ty; _ } -> ty | _ -> "" in
          (* A function known by name shows it; any other, #<fn>. *)
          let value =
            match e.kind with
            | _ when String.starts_with ~prefix:"(Task " ty -> js_string "#<task>"
            | Keyword k -> js_string (":" ^ k)
            | Var n when is_fn ty -> js_string ("#<fn " ^ written_as n ^ ">")
            | _ when is_fn ty -> js_string "#<fn>"
            | _ -> show_value ~names:true ~quoted:true (type_of e) (fst (expr [] e))
          in
          line (p "console.log(%s + %s);" value (js_string (" : " ^ ty)))
      | Expr e when shown || Ast.acts e -> (
          match e.kind with
          | Run task ->
              top_awaits := true;
              List.iter line (stmts ~task:true [] task (fun v -> [ v ^ ";" ]))
          (* Run for what it does, a send! or a set!, as vastra run runs it. *)
          | _ -> List.iter line (stmts [] e (fun v -> [ v ^ ";" ])))
      | On { handler; waits; _ } -> (
          let on takes env params binds body =
            let ret v = (if v = "undefined" then [] else [ v ^ ";" ]) @ [ "return;" ] in
            line
              (p "%s(%s, %s(%s)%s {\n%s\n});" (native "on") takes
                 (if waits then "function* " else "")
                 (String.concat ", " params) (if waits then "" else " =>")
                 (block (binds @ ending (stmts ~task:waits env body ret))))
          in
          let var (q : pattern) = match q.pat with PVar _ -> true | _ -> false in
          let named (env, js) n = let env, j = bind env n in (env, js @ [ j ]) in
          match (Ast.handler_pattern handler, Ast.handler_body handler) with
          | Some { pat = PCtor (c, ps); _ }, Some body when List.for_all var ps ->
              let env, params =
                List.fold_left named ([], []) (List.concat_map names ps)
              in
              on (js_string (tag c)) env params [] body
          (* Any other pattern: a test of the message, which is given whole. *)
          | Some pat, Some body ->
              let _, it = bind [] "message" in
              let tests, names = pattern it pat in
              let env, js = List.fold_left named ([], []) (List.map fst names) in
              let bind j (_, access) = p "const %s = %s;" j access in
              let binds = List.map2 bind js names in
              let test = if tests = [] then "true" else String.concat " && " tests in
              on (p "(%s) => %s" it test) env [ it ] binds body
          | _ -> fail "a handler's pattern")
      (* The ES modules the program's files import: each one's default export
         if it has one, else the module. *)
      | Ns { name; imports; _ } ->
          let import (i : Ast.import) spec =
            let js = global (name ^ "/" ^ i.local) in
            let named =
              if String.starts_with ~prefix:"$." js then
                String.sub js 2 (String.length js - 2)
              else js
            in
            let m = if !compact then fresh () else named ^ "Module" in
            let from = js_string (!address spec) in
            (* What is typed at a page's prompt runs inside a function. *)
            if !again = Typed then line (p "const %s = yield import(%s);" m from)
            else if !again <> Before then (
              import_lines := p "import * as %s from %s;" m from :: !import_lines;
              specs := ("import " ^ spec) :: !specs);
            line (declare "const" js (p "\"default\" in %s ? %s.default : %s" m m m))
          in
          List.iter (fun (i : Ast.import) -> Option.iter (import i) i.spec) imports
      | View { place; draw; _ } ->
          let d = fst (expr [] draw) in
          let view = native (if !again = Typed then "replace-view" else "view") in
          let d = if bounces [] draw then p "%s(%s)" (native "settled") d else d in
          line (p "%s(%s, %s);" view (fst (expr [] place)) d)
      | _ -> ());
      (* With --show, each form's line, as vastra FILE shows it. *)
      match top with
      | Expr _ -> ()
      | _ when show && shown -> line (p "console.log(%s);" (js_string (Session.outcome_to_string outcome)))
      | _ -> ())
    ours entries;
  (* Copies of generic functions, as their uses asked for them. *)
  while not (Queue.is_empty wanted) do
    let n, subst, js = Queue.pop wanted in
    let _, _, v = Hashtbl.find generics n in
    let v = if asks v then renamed (retyped subst) [] v else v in
    copying := subst;
    mine := Hashtbl.mem own n;
    Hashtbl.add made n
      (match v.kind with
      | Fn l -> function_ ~env:[] ~task:(gives_task n) ~self:n js l
      | _ -> declare "const" js (fst (expr [] v)));
    copying := []
  done;
  mine := true;
  again := Never;
  (* After its last line, the program handles the messages it sent; then it
     ends, and what it started stops with it. *)
  let sends = Hashtbl.mem natives (internal "send") in
  if sends then line (p "%s();" (native "handle-sent"));
  (* What the lines after a view did shows too. *)
  let rec after_view = function
    | (View _, _, _) :: rest -> rest
    | _ :: rest -> after_view rest
    | [] -> []
  in
  if List.exists acts (after_view entries) then line (p "%s();" (native "redraw"));
  List.iter
    (fun code -> pieces := (true, Always, fun () -> code) :: !pieces)
    (List.rev !helper_code);
  let pieces = List.rev !pieces in
  (* The texts of the pieces [keep] takes, given whether each is the program's
     own and when a save runs it again. *)
  let texts keep =
    List.filter (( <> ) "")
      (List.filter_map (fun (m, a, f) -> if keep m a then Some (f ()) else None) pieces)
  in
  let wraps code =
    if !top_awaits || sends then
      p "%s(function* () {\n%s\n});" (native "main") (block [ code ])
    else code
  in
  let file m a = m && a <> Typed && a <> Before in
  (* What each function and type of the program's names where calls nest, or data
     does: not a function's last step, nor what it calls with an @. They may go too
     deep where one comes back to itself. *)
  let within = Hashtbl.create 64 in
  let add (top, _, shown) =
    match top with
    | Def { name; value = { kind = Fn l; _ }; _ } when shown ->
        let last = last_calls l.body in
        let rec go (e : expr) =
          match e.kind with
          | Var x -> if List.memq e last then [] else [ x ]
          | Task_of { kind = Call { args; _ }; _ } -> List.concat_map go args
          | _ -> List.concat_map go (Ast.children e)
        in
        Hashtbl.replace within name.name (go l.body)
    | Type { name; ctors; shape; _ } when shown ->
        let fields = List.concat_map (fun (c : Ast.ctor) -> c.fields) ctors in
        let written = Option.to_list shape @ fields in
        Hashtbl.replace within name.name (List.concat_map Ast.type_names written)
    | _ -> ()
  in
  List.iter add entries;
  let back n _ found = found || comes_back within n in
  let deep = !live_page || Hashtbl.fold back within false in
  let first = if deep then p "%s();\n" (native "say-too-deep") else "" in
  let code = first ^ wraps (String.concat "\n" (texts file)) in
  (* What a save sends a page printed with --live: its handlers and views given
     again, as are its functions and constructors, and the values in [fresh]. *)
  let anew = if !live_page then native "anew" else "" in
  (* The REPL into a page runs what was typed through reply, which a page
     printed with --live has from the start: it runs tasks. *)
  if !live_page then ignore (native "reply");
  let again_code fresh =
    let picked m = function
      | Always -> m
      | When n -> m && List.mem n fresh
      | Never | Typed | Before -> false
    in
    let ctors =
      List.filter_map
        (fun (m, _, _, def) -> if m then Some def else None)
        (List.rev !constructors)
    in
    wraps (String.concat "\n" ((p "%s();" anew :: ctors) @ texts picked))
  in
  (* What was typed at the prompt now, as a task for the page's answer: what it
     shows for each expression; the values it gave become *1, unless it was
     only to see them. *)
  let typed_code ~kept =
    let ctors = List.rev_map (fun (_, _, _, def) -> def) !typed_ctors in
    (* The copies of the program's generic functions, which the page may lack
       for the types this asks for. *)
    let copies = List.filter (( <> ) "") (List.rev_map (fun f -> f ()) !copied) in
    let given =
      [ "for (const value of results) {";
        "  $[\"*3\"] = $[\"*2\"];";
        "  $[\"*2\"] = $[\"*1\"];";
        "  $[\"*1\"] = value;";
        "}" ]
    in
    let typed = texts (fun _ a -> a = Typed) in
    let body =
      ctors @ copies @ List.rev !helper_code @ typed @ if kept then given else []
    in
    let body = ("const shown = [], results = [];" :: body) @ [ "return shown;" ] in
    p "(function* () {\n%s\n})" (block body)
  in
  ( List.rev_map (fun (m, js, used, def) -> (m, js, used (), def)) !constructors,
    texts (fun m _ -> not m),
    String.concat "\n" (List.rev !import_lines @ [ code ]),
    !specs,
    Hashtbl.fold (fun k () acc -> k :: acc) natives [],
    Hashtbl.fold (fun path js acc -> (path, js) :: acc) exports [],
    vastra, again_code, typed_code )

(* The runtime's functions the program uses, and those they use. *)
let runtime used =
  (* A paragraph uses another when its code names it: not in a comment or a
     string. Each one's words, read once. *)
  let named = List.map (fun (n, c) -> (n, (c, tokens c))) (runtime_chunks ()) in
  let rec close seen = function
    | [] -> seen
    | n :: rest when List.mem n seen -> close seen rest
    | n :: rest -> (
        match List.assoc_opt n named with
        | None -> fail ("native " ^ n)
        | Some (_, words) -> close (n :: seen) (rest @ List.filter_map (fun (m, _) -> if m <> n && List.mem m words then Some m else None) named))
  in
  let taken = close [] used in
  let chunks = List.filter_map (fun (n, chunk) -> if List.mem n taken then Some chunk else None) named in
  ( List.map (fun (c, _) -> if !compact then shorten c else c) chunks,
    fun n -> List.exists (fun (_, words) -> List.mem n words) chunks )

(* What the program reaches in vastra, by path: { on, html: { element: htmlElement } }.
   A name set! changes is read through a getter, and set through a setter by another
   file's use of a macro and, with --live, by the prompt. *)
let rec object_ entries =
  let heads = List.sort_uniq compare (List.map (fun (path, _) -> List.hd path) entries) in
  let item k =
    match List.filter (fun (path, _) -> List.hd path = k) entries with
    | [ ([ _ ], js) ] when String.starts_with ~prefix:"get:" js ->
        let x = String.sub js 4 (String.length js - 4) in
        p "get %s() { return %s; }, set %s(v) { %s = v; }" k x k x
    | [ ([ _ ], js) ] -> if js = k then k else p "%s: %s" k js
    | group -> p "%s: %s" k (object_ (List.filter_map (fun (path, js) -> match path with _ :: (_ :: _ as rest) -> Some (rest, js) | _ -> None) group))
  in
  let items = List.map item heads in
  let line = "{ " ^ String.concat ", " items ^ " }" in
  if String.length line <= 72 && not (String.contains line '\n') then line
  else "{\n" ^ String.concat "\n" (indent (List.map (fun i -> i ^ ",") items)) ^ "\n}"

(* The names a piece of the vastra part gives at its top: function f, const x. *)
let tops piece =
  List.filter_map
    (fun line ->
      match String.split_on_char ' ' line with
      | ("function" | "function*" | "const" | "let" | "class") :: w :: _ ->
          Some (List.hd (String.split_on_char '(' w))
      | _ -> None)
    (String.split_on_char '\n' piece)

(* A paragraph of the runtime that holds values, such as the handlers. *)
let keeps_state piece =
  List.exists
    (fun line ->
      String.starts_with ~prefix:"const " line || String.starts_with ~prefix:"let " line)
    (String.split_on_char '\n' piece)

(* vastra.html.child = htmlChild, making vastra.html when there is none. A
   getter is given again by each save or entry at the prompt that uses it. *)
let assign root (path, js) =
  match List.rev path with
  | [] -> ""
  | last :: heads ->
      let parent = List.fold_left (p "(%s.%s ??= {})") root (List.rev heads) in
      if String.starts_with ~prefix:"get:" js then
        let x = String.sub js 4 (String.length js - 4) in
        let set = if !live_page then p ", set: (v) => (%s = v)" x else "" in
        p "Object.defineProperty(%s, \"%s\", { get: () => %s%s, %s });"
          parent last x set "enumerable: true, configurable: true"
      else p "%s.%s = %s;" parent last js

(* The program [source], read from [path], as JavaScript: what its vastra part
   gives, the whole file, and for --live what a save sends, and what a page's
   prompt sends. *)
let printed ~show ?typed ?entry path source =
  let ctors, library, code, imports, natives, exports, name, again, typed_code =
    program ~show ?typed ?entry path source
  in
  let rt, mentioned = runtime natives in
  (* A constructor is defined when the program or the runtime uses it. *)
  let ctors m =
    List.filter_map
      (fun (m', js, used, def) ->
        if m' = m && (used || mentioned js) then Some def else None)
      ctors
  in
  let section title parts =
    match List.filter (( <> ) "") parts with
    | [] -> ""
    | parts -> "// " ^ title ^ "\n\n" ^ String.concat "\n\n" parts
  in
  let inside =
    List.filter (( <> ) "")
      [
        section "Its runtime." [ String.concat "\n\n" rt ];
        section "Its library, compiled."
          [ String.concat "\n" (ctors false); String.concat "\n" library ];
      ]
  in
  (* For --live, the vastra part runs what a save adds inside it, where it
     reaches the runtime's state. *)
  let given =
    if !live_page then ([ "extend" ], "(code) => eval(code)") :: exports else exports
  in
  let vastra =
    if exports = [] then ""
    else
      p "// Vastra: the parts this program uses.\n\nconst %s = (() => {\n%s\n})();" name
        (block
           (List.map (fun s -> s ^ "\n") inside @ [ "return " ^ object_ given ^ ";" ]))
  in
  (* The program's names, under a name none of them prints as: camel gives
     letters, digits and _ only. *)
  let table = if !live_page then "const $ = {};" else "" in
  let own =
    section (Filename.basename path) [ table; String.concat "\n" (ctors true); code ]
  in
  let all = String.concat "\n\n" (List.filter (( <> ) "") [ vastra; own ]) in
  (* What the vastra part gives: the names its pieces declare, and its paths
     (.html.child), which a page keeps while it runs, as it does what it imports. *)
  let pieces =
    List.map (fun c -> (c, true)) rt
    @ List.map (fun c -> (c, false)) (ctors false @ library)
  in
  let path_name path = "." ^ String.concat "." path in
  let kept =
    List.sort_uniq compare
      (List.concat_map (fun (c, _) -> tops c) pieces
      @ List.map (fun (path, _) -> path_name path) exports
      @ imports)
  in
  (* What a page whose vastra part gives [known] lacks of it, as code that adds
     it. None when it must start with what it lacks: a piece that holds values, or a
     module. *)
  let extend known =
    let lacks names = List.exists (fun n -> not (List.mem n known)) names in
    let missing = List.filter (fun (c, _) -> lacks (tops c)) pieces in
    let paths = List.filter (fun (path, _) -> lacks [ path_name path ]) exports in
    let held (c, runtime) = runtime && keeps_state c in
    if lacks imports || List.exists held missing then None
    else
      match List.map fst missing @ List.map (assign name) paths with
      | [] -> Some ""
      | added -> Some (p "%s.extend(%s);\n" name (js_string (String.concat "\n" added)))
  in
  (* What a save sends such a page: what it lacks, then the program's code
     again; and what the prompt sends it. *)
  let again known fresh = Option.map (fun e -> e ^ again fresh) (extend known) in
  let typed known ~kept = Option.map (fun e -> e ^ typed_code ~kept) (extend known) in
  (* With [after], in a block, so that the programs of one page don't meet. A file
     that imports is a module, which is apart as it is. *)
  let file after =
    let all = (if !compact then compactify all else all) ^ "\n" ^ after in
    if imports = [] then "{\n" ^ all ^ "}\n" else all
  in
  (kept, file, again, typed)

let refusals f =
  match f () with
  | x -> Ok x
  | exception Refused message -> Error message
  | exception Unsupported what ->
      Error ("vastra build --js: " ^ what ^ " is not written as JavaScript yet")

(* The program [source], read from [path], as JavaScript: compact, or laid out
   for a reader; and where it copies a vector or a map. *)
let build ~show ~readable ~live:to_live path source =
  live_page := to_live;
  address := Fun.id;
  compact := not (readable || to_live);
  refusals (fun () -> let _, file, _, _ = printed ~show path source in (file "", !copied))

(* For vastra serve, a program printed with --live: what its vastra part gives,
   which a page keeps while it runs; the whole file, and what is given after it,
   for a page that loads it;
   what a save sends a page that loaded it, given what the page's vastra part
   gives and the names fresh since; and what its prompt sends it. *)
type live = {
  kept : string list;
  file : string -> string;
  again : string list -> string list -> string option;
  typed : string list -> kept:bool -> string option;
}

(* With [entry]: what a page's prompt took before, [typed], then [entry],
   typed now, which [typed] gives as a task. [address]: of what it imports. *)
let live ?typed ?entry ~address:found path source =
  live_page := true;
  address := found;
  compact := false;
  refusals (fun () ->
      let kept, file, again, typed = printed ~show:false ?typed ?entry path source in
      { kept; file; again; typed })
