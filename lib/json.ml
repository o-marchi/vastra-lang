(* JSON text → the Json type of the module vastra.json, as an Vastra Result. *)

open Value

exception Bad of string

let ctor name args = Ctor ("vastra.json/" ^ name, args)

(* A native told a written type is given its description first. *)
type Value.opaque += Shape of Shape.t

let told shape = function
  | Builtin b ->
      Builtin { b with run = (fun args -> b.run (Opaque (Shape shape) :: args)) }
  | _ -> raise (Internal "a type told to what is not a native")

(* What an object holds, as written: a key written twice keeps its first place and its
   last value. *)
let once written =
  let keys = List.map fst written in
  if List.compare_lengths (List.sort_uniq String.compare keys) keys = 0 then written
  else
    let last = Hashtbl.create 16 in
    List.iter (fun (k, v) -> Hashtbl.replace last k v) written;
    let first (k, _) =
      let v = Hashtbl.find_opt last k in
      Hashtbl.remove last k;
      Option.map (fun v -> (k, v)) v
    in
    List.filter_map first written

let parse text =
  let pos = ref 0 in
  let peek () = if !pos < String.length text then Some text.[!pos] else None in
  let fail what =
    let at = min !pos (String.length text) in
    let line, start, _ = Diagnostic.line_of text at in
    let character = Diagnostic.char_count text start at + 1 in
    raise (Bad (Printf.sprintf "%s at line %d, character %d" what line character))
  in
  let rec blank () =
    match peek () with
    | Some (' ' | '\n' | '\r' | '\t') ->
        incr pos;
        blank ()
    | _ -> ()
  in
  let starts s =
    !pos + String.length s <= String.length text
    && String.sub text !pos (String.length s) = s
  in
  let expect s =
    if
      !pos + String.length s <= String.length text
      && String.sub text !pos (String.length s) = s
    then pos := !pos + String.length s
    else fail ("expected " ^ s)
  in
  (* The four hex digits of a \u escape, as a UTF-16 code unit. *)
  let hex4 () =
    let digits = if !pos + 4 <= String.length text then String.sub text !pos 4 else "" in
    let hex = function '0' .. '9' | 'a' .. 'f' | 'A' .. 'F' -> true | _ -> false in
    if digits = "" || not (String.for_all hex digits) then fail "invalid \\u escape";
    pos := !pos + 4;
    int_of_string ("0x" ^ digits)
  in
  let string () =
    expect "\"";
    let b = Buffer.create 16 in
    let rec go () =
      match peek () with
      | None -> fail "unterminated string"
      | Some '"' -> incr pos
      | Some '\\' -> (
          incr pos;
          let c = peek () in
          incr pos;
          match c with
          | Some ('"' | '\\' | '/') ->
              Buffer.add_char b (Option.get c);
              go ()
          | Some 'n' ->
              Buffer.add_char b '\n';
              go ()
          | Some 't' ->
              Buffer.add_char b '\t';
              go ()
          | Some 'r' ->
              Buffer.add_char b '\r';
              go ()
          | Some 'b' ->
              Buffer.add_char b '\b';
              go ()
          | Some 'f' ->
              Buffer.add_char b '\012';
              go ()
          | Some 'u' ->
              (* Beyond U+FFFF, a character is two escapes: a UTF-16 surrogate pair. *)
              let start = !pos in
              let code =
                match hex4 () with
                | high when high >= 0xD800 && high < 0xDC00 && starts "\\u" -> (
                    pos := !pos + 2;
                    match hex4 () with
                    | low when low >= 0xDC00 && low < 0xE000 ->
                        0x10000 + ((high - 0xD800) lsl 10) + (low - 0xDC00)
                    | _ -> high (* still half a pair: rejected below *))
                | code -> code
              in
              if not (Uchar.is_valid code) then (
                pos := start;
                fail "invalid \\u escape");
              Buffer.add_utf_8_uchar b (Uchar.of_int code);
              go ()
          | _ ->
              decr pos;
              fail "invalid escape")
      | Some c ->
          Buffer.add_char b c;
          incr pos;
          go ()
    in
    go ();
    Buffer.contents b
  in
  let rec value () =
    blank ();
    match peek () with
    | Some '{' ->
        incr pos;
        blank ();
        let rec fields acc =
          blank ();
          let k = string () in
          blank ();
          expect ":";
          let v = value () in
          blank ();
          match peek () with
          | Some ',' ->
              incr pos;
              fields ((k, v) :: acc)
          | _ ->
              expect "}";
              once (List.rev ((k, v) :: acc))
        in
        if peek () = Some '}' then (
          incr pos;
          ctor "JObject" [ Vector [||] ])
        else
          let held = List.map (fun (k, v) -> entry (Str k) v) (fields []) in
          ctor "JObject" [ Vector (Array.of_list held) ]
    | Some '[' ->
        incr pos;
        blank ();
        let rec items acc =
          let v = value () in
          blank ();
          match peek () with
          | Some ',' ->
              incr pos;
              items (v :: acc)
          | _ ->
              expect "]";
              List.rev (v :: acc)
        in
        if peek () = Some ']' then (
          incr pos;
          ctor "JArray" [ Vector [||] ])
        else ctor "JArray" [ Vector (Array.of_list (items [])) ]
    | Some '"' -> ctor "JString" [ Str (string ()) ]
    | Some ('t' | 'f' | 'n') -> (
        match
          List.find_opt
            (fun (word, _) -> starts word)
            [
              ("true", ctor "JBool" [ Bool true ]);
              ("false", ctor "JBool" [ Bool false ]);
              ("null", ctor "JNull" []);
            ]
        with
        | Some (word, v) ->
            pos := !pos + String.length word;
            v
        | None -> fail "expected a JSON value")
    | Some ('-' | '0' .. '9') -> (
        let start = !pos in
        while
          match peek () with
          | Some ('-' | '+' | '.' | 'e' | 'E' | '0' .. '9') -> true
          | _ -> false
        do
          incr pos
        done;
        let written = String.sub text start (!pos - start) in
        let digit = function '-' | '0' .. '9' -> true | _ -> false in
        match float_of_string_opt written with
        | Some f when Float.abs f >= 0x1p53 && String.for_all digit written ->
            ctor "JBigInt" [ Int (Z.of_string written) ]
        | Some f -> ctor "JNumber" [ Float f ]
        | None ->
            pos := start;
            fail "invalid number")
    | _ -> fail "expected a JSON value"
  in
  match
    let v = value () in
    blank ();
    if !pos <> String.length text then fail "unexpected text after the JSON value";
    v
  with
  | v -> Ctor ("Ok", [ v ])
  | exception Bad message -> Ctor ("Err", [ Str message ])

(* A JObject's keys, each with what it holds. *)
let by_key entries =
  let pair = function
    | Record e -> (
        match field "key" e with
        | Str k -> (k, field "value" e)
        | _ -> raise (Internal "a key"))
    | _ -> raise (Internal "an entry")
  in
  Array.map pair entries

let of_default = function
  | Types.Whole n -> Int n
  | Decimal f -> Float f
  | Text s -> Str s
  | Truth b -> Bool b
  | One k -> Ctor (k, [])

(* [j], a Json value, as a value of the written type [shape], or why it
   isn't one, saying where: in [1].gender: expected a string, found a number. *)
let decode (shape : Shape.t) j =
  let quoted s = "\"" ^ escape s ^ "\"" in
  let rec alternatives = function
    | [ a; b ] -> a ^ " or " ^ b
    | a :: (_ :: _ as rest) -> a ^ ", " ^ alternatives rest
    | words -> String.concat "" words
  in
  let found = function
    | Ctor ("vastra.json/JString", [ Str s ]) -> quoted s
    | Ctor ("vastra.json/JNull", []) -> "null"
    | Ctor ("vastra.json/JBool", _) -> "a boolean"
    | Ctor (("vastra.json/JNumber" | "vastra.json/JBigInt"), _) -> "a number"
    | Ctor ("vastra.json/JArray", _) -> "an array"
    | _ -> "an object"
  in
  (* [named]: the maps around that hold themselves, nearest first. [path]: where [j]
     is, innermost first, as [1] and .gender. *)
  let rec go named path (shape : Shape.t) j =
    let fail what =
      let where = String.concat "" (List.rev path) in
      let where =
        if String.starts_with ~prefix:"." where then
          String.sub where 1 (String.length where - 1)
        else where
      in
      raise (Bad (if where = "" then what else Printf.sprintf "in %s: %s" where what))
    in
    let expected what = fail (Printf.sprintf "expected %s, found %s" what (found j)) in
    let inside step = go named (step :: path) in
    match (shape, j) with
    | (Json | Outside), _ -> j
    | Named s, _ -> go (shape :: named) path s j
    | Again i, _ -> go (List.drop (i + 1) named) path (List.nth named i) j
    | String, Ctor ("vastra.json/JString", [ s ]) -> s
    | Bool, Ctor ("vastra.json/JBool", [ b ]) -> b
    | Float, Ctor ("vastra.json/JNumber", [ f ]) -> f
    | Float, Ctor ("vastra.json/JBigInt", [ Int n ]) -> Float (Z.to_float n)
    | Int, Ctor ("vastra.json/JBigInt", [ n ]) -> n
    | Int, Ctor ("vastra.json/JNumber", [ Float f ]) ->
        let exact = Float.abs f < 0x1p53 in
        if exact && Float.is_integer f then Int (Z.of_float f)
        else
          let why = if exact then "" else ", which may be rounded" in
          fail ("expected a whole number, found " ^ Util.float_to_string f ^ why)
    | Option _, Ctor ("vastra.json/JNull", []) -> Ctor ("None", [])
    | Option s, _ -> Ctor ("Some", [ go named path s j ])
    | Or (_, default), Ctor ("vastra.json/JNull", []) -> of_default default
    | Or (s, _), _ -> go named path s j
    | Vector s, Ctor ("vastra.json/JArray", [ Vector items ]) ->
        Vector (Array.mapi (fun i x -> inside (Printf.sprintf "[%d]" i) s x) items)
    | Record keys, Ctor ("vastra.json/JObject", [ Vector entries ]) ->
        let given = by_key entries in
        let last k found (k', v) = if k' = k then Some v else found in
        let field (k, s) =
          match (Array.fold_left (last k) None given, s) with
          | Some x, _ -> (k, inside ("." ^ k) s x)
          | None, Shape.Option _ -> (k, Ctor ("None", []))
          | None, Or (_, default) -> (k, of_default default)
          | None, _ -> fail (Printf.sprintf "missing field \"%s\"" k)
        in
        Record (Array.of_list (Util.map_in_order field keys))
    | Words words, _ -> (
        let given =
          match j with Ctor ("vastra.json/JString", [ Str w ]) -> Some w | _ -> None
        in
        match List.find_opt (fun (_, w) -> Some w = given) words with
        | Some (ctor, _) -> Ctor (ctor, [])
        | None -> expected (alternatives (List.map (fun (_, w) -> quoted w) words)))
    | String, _ -> expected "a string"
    | Bool, _ -> expected "a boolean"
    | Float, _ -> expected "a number"
    | Int, _ -> expected "a whole number"
    | Vector _, _ -> expected "an array"
    | Record _, _ -> expected "an object"
  in
  match go [] [] shape j with
  | v -> Ctor ("Ok", [ v ])
  | exception Bad why -> Ctor ("Err", [ Str why ])

(* [v] as JSON text. *)
let encode v =
  let b = Buffer.create 64 in
  let add = Buffer.add_string b in
  let text s =
    let char = function
      | '"' -> add "\\\""
      | '\\' -> add "\\\\"
      | '\n' -> add "\\n"
      | '\r' -> add "\\r"
      | '\t' -> add "\\t"
      | '\b' -> add "\\b"
      | '\012' -> add "\\f"
      | c when c < ' ' -> add (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c
    in
    add "\"";
    String.iter char s;
    add "\""
  in
  let list opening one items closing =
    add opening;
    List.iteri (fun i x -> if i > 0 then add ","; one x) items;
    add closing
  in
  let rec go = function
    | Str s -> text s
    (* A whole number is one in JSON too, and what is no number is null. *)
    | Float f when Float.is_integer f && Float.abs f < 0x1p53 ->
        add (Printf.sprintf "%.0f" (f +. 0.))
    | Float f when not (Float.is_finite f) -> add "null"
    | Vector xs -> list "[" go (Array.to_list xs) "]"
    | Record fields -> list "{" key (Array.to_list fields) "}"
    | Ctor ("vastra.json/JObject", [ Vector entries ]) ->
        list "{" key (Array.to_list (by_key entries)) "}"
    | Ctor (("None" | "vastra.json/JNull"), []) -> add "null"
    | Ctor (c, []) -> text (Hashtbl.find words c)
    | Ctor (_, x :: _) -> go x
    | Global (cell, types) -> go (at !cell types)
    | v -> add (to_string v)
  and key (k, v) =
    text k;
    add ":";
    go v
  in
  go v;
  Buffer.contents b
