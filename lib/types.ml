(* Records are rows: {:name String | r} is open, {:name String} closed. *)

(* Constraints on type variables, from most to least specific: a whole number
   is a number, a number is comparable, JSON can write a comparable type, and what
   it can write is equatable.
   A child of html is an element of that html, a String, or a vector of
   children. [Asked (k, asks)]: what matches on types go by, met besides by [k]. *)
type constr =
  | Integer
  | Number
  | Comparable
  | Encodable
  | Equatable
  | Child of t
  | Asked of constr option * asked list

(* What a match on types asks: which of the types its clauses take is the type
   of its [value], which holds the constrained variable. It is one of them,
   unless the match ends with a clause for the rest. [some]: a clause takes only
   some values of its type, as {:name "Ana"} does. *)
and asked = { value : t; takes : t list; rest : bool; some : bool }

and t =
  | Var of int
  | Gen of int
  | Con of string * t list
  | Fun of t list * t * t (* the parameters, the result, whether it acts *)
  | Record of t
  | Row_empty
  | Row_extend of string * t * t
  (* A part of a name's type that its uses fix: one unknown for the
     whole session, never generic, named after its state. What fixed it is in
     [Infer.env]. *)
  | Unknown of int * string

(* vars.(i) is the constraint of [Gen i]. [holds]: the literals a number
   variable [Gen i] must hold, as (i, (lowest, highest)). [told]: the variable
   a native is told by the type written on a let, and what it is when none
   is. [marked]: [ty] as written, with the marks of the types that have defaults. *)
type scheme = {
  vars : constr option array;
  ty : t;
  holds : (int * (Z.t * Z.t)) list;
  told : (int * t) option;
  marked : t option;
}

let mono ?marked ty = { vars = [||]; ty; holds = []; told = None; marked }
let con name = Con (name, [])
let int = con "Int"
let float = con "Float"
let str = con "String"
let bool = con "Bool"
let unit = con "Unit"

(* Whether calling a function changes the file's names, as a last part
   of its type no one writes: [acts] does, [plain] never does, and a variable
   acts when the functions that share it do. *)
let acts = con "acts"
let plain = con "plain"

let vector a = Con ("Vector", [ a ])

(* The rest of a row, whatever it is. *)
let others = Gen (-1)

(* What a map has under a key it may lack, as one given to a function that sets the
   key: [v] is a variable until the map is known, then [there t] or [gone]. *)
let maybe v = Con ("macro/Maybe", [ v ])
let there t = Con ("macro/There", [ t ])
let gone = con "macro/Gone"

let rec tail = function Row_extend (_, _, rest) -> tail rest | t -> t

(* A key that is gone stays said while the rest of the row isn't known. *)
let row_extend k t rest =
  match t with
  | Con ("macro/Maybe", [ Con ("macro/There", [ t ]) ]) -> Row_extend (k, t, rest)
  | Con ("macro/Maybe", [ g ]) when g = gone && tail rest = Row_empty -> rest
  | t -> Row_extend (k, t, rest)

(* [t] with [f] of each leaf; [con] makes its types with arguments. *)
let rec map_type ?(con = fun n ts -> Con (n, ts)) f t =
  let map_type = map_type ~con in
  match t with
  | Con (n, args) -> con n (Util.map_in_order (map_type f) args)
  | Fun (ps, r, e) ->
      let ps = Util.map_in_order (map_type f) ps in
      let r = map_type f r in
      Fun (ps, r, map_type f e)
  | Record row -> Record (map_type f row)
  | Row_extend (k, fld, rest) ->
      let fld = map_type f fld in
      row_extend k fld (map_type f rest)
  | ty -> f ty

(* A key's default in a type: what it holds where it is left out. *)
type default =
  | Whole of Z.t
  | Decimal of float
  | Text of string
  | Truth of bool
  | One of string (* an enum's value *)

(* [t], a map as written by the name of a type that gives some of its keys a default:
   the [i]th map of the type [key]. The mark says how to fill in a map given there, and
   comes off before [t] meets another type: only where the type is written does a
   default fill in. *)
let mark key i t = Con ("macro/Defaults", [ t; Con (key, [ con (string_of_int i) ]) ])

let unmarked =
  let con n = function
    | [ t; _ ] when n = "macro/Defaults" -> t
    | ts -> Con (n, ts)
  in
  map_type ~con Fun.id

let constraints =
  [
    ("integer", Integer);
    ("number", Number);
    ("comparable", Comparable);
    ("encodable", Encodable);
    ("equatable", Equatable);
  ]

(* In what a clause takes, a type its number or its condition needs: any that
   meets [k], [a] being the one it is, or, with "same", the one that [a], from
   around the match, turns out to be. *)
let any k a = Con (k, [ a ])

(* [t] with [f k a] for each [any k a]. *)
let each_any f =
  let con n = function
    | [ a ] when n = "same" || List.mem_assoc n constraints -> f n a
    | ts -> Con (n, ts)
  in
  map_type ~con Fun.id

(* What the variables of a type must be for it to meet [k], if it can: here, of a type
   that none of the others is in. *)
let meets k t =
  let met =
    match (k, t) with
    | "integer", Con (n, []) -> Num.is_name n && n <> "Float"
    | "number", Con (n, []) -> Num.is_name n
    | "comparable", Con (n, []) -> Num.is_name n || n = "String"
    | _ -> false
  in
  if met then Some [] else None

(* Whether every type that meets [j] meets [k]. *)
let implies j k =
  match (List.assoc_opt j constraints, List.assoc_opt k constraints) with
  | Some j, Some k -> j <= k
  | _ -> false

(* The variables of a type, each as often as it is there. *)
let rec variables_in = function
  | Var v -> [ v ]
  | Con (_, ts) -> List.concat_map variables_in ts
  | Fun (ps, r, e) -> List.concat_map variables_in (ps @ [ r; e ])
  | Record r -> variables_in r
  | Row_extend (_, t, rest) -> variables_in t @ variables_in rest
  | _ -> []

let rec has_var = function
  | Var _ -> true
  | Con (_, ts) -> List.exists has_var ts
  | Fun (ps, r, _) -> List.exists has_var (r :: ps)
  | Record r -> has_var r
  | Row_extend (_, t, rest) -> has_var t || has_var rest
  | _ -> false

(* Whether a type says keys that a map must have. *)
let rec has_keys = function
  | Row_extend _ | Row_empty -> true
  | Record t -> has_keys t
  | Con (_, ts) -> List.exists has_keys ts
  | Fun (ps, r, _) -> List.exists has_keys (r :: ps)
  | _ -> false

(* The keys a row may lack, those it has and their types, and what follows them. *)
let rec unsure = function
  | Row_extend (k, Con ("macro/Maybe", [ v ]), rest) -> (k, v) :: unsure rest
  | Row_extend (_, _, rest) -> unsure rest
  | _ -> []

let rec fields = function
  | Row_extend (_, Con ("macro/Maybe", _), rest) -> fields rest
  | Row_extend (k, t, rest) -> (k, t) :: fields rest
  | _ -> []

(* Whether a clause that takes [clause] can take a value of type [value]: what
   each part of [value] not known yet must be for it, and what each variable of
   the clause is, one type wherever it is. [shape]: the map a named map that
   holds itself is. *)
let fit ?(meets = meets) ~shape value clause =
  let unknown = ref [] and own = ref [] in
  let must part t =
    unknown := (part, t) :: !unknown;
    true
  in
  (* [met]: the named maps opened. [parts]: what is compared are two parts of
     the value, where a variable of the clause is. *)
  let rec go ?(parts = false) met value clause =
    let go = go ~parts in
    let all xs ys = List.length xs = List.length ys && List.for_all2 (go met) xs ys in
    match (value, clause) with
    | _ when parts && value = clause -> true
    | _, Con ("same", [ a ]) -> same met value a
    | _, (Var _ | Gen _) when parts -> must clause value
    | _, (Var v | Gen v) -> (
        match List.assoc_opt v !own with
        | Some t -> same met value t
        | None ->
            own := (v, value) :: !own;
            true)
    | _, Con (k, [ a ]) when value = a && List.mem_assoc k constraints -> true
    | (Var _ | Gen _), _ -> must value clause
    | Con (("Vector" | "Buffer"), [ a ]), Con (("Vector" | "Buffer"), [ b ]) -> go met a b
    | Con (a, xs), Con (b, ys) when a = b -> all xs ys
    | Con (j, [ b ]), Con (k, [ a ]) when implies j k -> go met b a
    | Con (j, [ b ]), Con (k, _) when implies k j -> go met b clause
    | _, Con (k, [ a ]) when List.mem_assoc k constraints -> (
        match meets k value with
        | Some parts -> List.for_all (fun (v, t) -> must v t) parts && go met value a
        | None -> false)
    | (Con _, _ | _, Con _) when List.mem (value, clause) met -> true
    | Con (n, xs), _ when shape n xs <> None ->
        go ((value, clause) :: met) (Option.get (shape n xs)) clause
    | _, Con (n, ys) when shape n ys <> None ->
        go ((value, clause) :: met) value (Option.get (shape n ys))
    | Fun (ps, r, e), Fun (qs, s, f) -> all (e :: r :: ps) (f :: s :: qs)
    | Record a, Record b -> go met a b
    | (Row_empty | Row_extend _), (Row_empty | Row_extend _) -> (
        let has = fields value and asks = fields clause in
        let may_have = unsure value and may_ask = unsure clause in
        let last = tail value and closed = tail clause = Row_empty in
        let without other = List.filter (fun (k, _) -> not (List.mem_assoc k other)) in
        let row = List.fold_right (fun (k, t) rest -> Row_extend (k, t, rest)) in
        let shared (k, t) =
          match (List.assoc_opt k has, List.assoc_opt k may_have) with
          | Some v, _ -> go met v t
          | None, Some v -> go met v (there t)
          | None, None -> true
        (* A key that the clause's lines set. *)
        and added (k, v) =
          match (List.assoc_opt k has, List.assoc_opt k may_have) with
          | Some t, _ -> go met (there t) v
          | None, Some w -> go met w v
          | None, None -> last <> Row_empty || go met gone v
        in
        let unasked keys = without asks (without may_ask keys) in
        let more = unasked has and unsure = unasked may_have in
        let missing = without has (without may_have asks) in
        let no_more () = more = [] && List.for_all (fun (_, v) -> go met v gone) unsure in
        List.for_all shared asks
        && List.for_all added may_ask
        &&
        match (missing, last) with
        | [], _ when not closed ->
            let unsure = List.map (fun (k, v) -> (k, maybe v)) unsure in
            go met (row more (row unsure last)) (tail clause)
        | _ :: _, Row_empty -> false
        | _ ->
            ((not closed) || no_more ())
            && (last = Row_empty
               || must last (row missing (if closed then Row_empty else others))))
    | _ -> false
  and same met a b = go ~parts:true met a b in
  let its = function
    | (Var v | Gen v) as t -> Option.value (List.assoc_opt v !own) ~default:t
    | t -> t
  in
  let holds_itself = function
    | part, Con (k, [ a ]) when List.mem_assoc k constraints && a = part -> false
    | Var v, t -> List.mem v (variables_in t)
    | _ -> false
  in
  if not (go [] value clause) then None
  else
    let unknown = List.rev_map (fun (part, t) -> (part, map_type its t)) !unknown in
    if List.exists holds_itself unknown then None else Some (unknown, !own)

(* [t] with a type's parameters, [Gen i], replaced by [args]. *)
let given args = map_type (function Gen i -> List.nth args i | t -> t)

(* Of two constraints on one variable, the more specific. *)
let stronger a b = if a < b then a else b

let number = function
  | Some (Integer | Number | Asked (Some (Integer | Number), _)) -> true
  | _ -> false

(* A generic function is told the types of its number variables, as a literal
   of that type needs it at run time, those a match in it goes by, and those it
   writes as JSON. *)
let told = function Some (Integer | Number | Encodable | Asked _) -> true | _ -> false

(* Names variables in order of appearance: a, b, ... for types, r, s, ... for
   rows, number, comparable, ... for constrained ones. One namer per message
   keeps names consistent across the types it shows. *)
type namer = {
  plain : bool; (* in an error: unknown parts are _ *)
  names : (t, string) Hashtbl.t;
  counts : (string, int) Hashtbl.t;
  constr_of : t -> constr option;
  shown : string -> string; (* a type's name as typed where it is shown *)
}

let namer ?(plain = false) ?(constr_of = fun _ -> None) ?(shown = Fun.id) () =
  {
    plain;
    names = Hashtbl.create 8;
    counts = Hashtbl.create 4;
    constr_of;
    shown;
  }

(* The types a match lets [ty], or a variable in it, be: what is shown for it. *)
let one_of n ty =
  let vars t =
    let found = ref [] in
    let see = function
      | (Var _ | Gen _) as v ->
          found := v :: !found;
          v
      | t -> t
    in
    ignore (map_type see t);
    !found
  in
  let asked { value; takes; rest; _ } =
    let each = List.filter_map (fit ~shape:(fun _ _ -> None) value) takes in
    let each = List.map fst each in
    if rest || List.mem [] each then None
    else if value = ty then Some takes
    (* A type the match goes by from around it is not one of those. *)
    else if not (List.mem ty (vars value)) then None
    else
      let at = List.filter_map (fun (v, t) -> if v = ty then Some t else None) in
      match List.concat_map at each with
      | [] -> None
      | ts ->
          let add ts t = if List.mem t ts then ts else ts @ [ t ] in
          Some (List.fold_left add [] ts)
  in
  let asks v = match n.constr_of v with Some (Asked (_, asks)) -> asks | _ -> [] in
  List.find_map asked (List.concat_map asks (vars ty))

(* How a function shows: Fn! may change the state. One [given] to another shows
   Fn! when it may be of either kind, and what takes it then acts when it does. *)
let fn_name given = function
  | Con ("acts", []) -> "Fn!"
  | (Var _ | Gen _) when given -> "Fn!"
  | _ -> "Fn"

(* In an error, a part not known is _, and a number left open is number or
   integer, the literals that make it; what else a constraint allows is said
   in words. *)
let rec plain_name n v =
  match (one_of n v, n.constr_of v) with
  | Some ts, _ -> union n ts
  | _, (Some (Number | Integer | Asked (Some (Number | Integer), _)) as k) ->
      constr_name k
  | _ -> "_"

and constr_name = function
  | Some Integer -> "integer"
  | Some Number -> "number"
  | Some Comparable -> "comparable"
  | Some Encodable -> "encodable"
  | Some Equatable -> "equatable"
  | Some (Child _) -> "child"
  | Some (Asked (k, _)) -> constr_name k
  | None -> "_"

(* The types of an error that can have several. *)
and each_error = function
  | Con ("macro/Errors", [ a; b ]) -> a :: each_error b
  | t -> [ t ]

and union n ts =
  String.concat "|" (Util.map_in_order (fun t -> Pretty.flat (doc_with n t)) ts)

and var_name n v row =
  match Hashtbl.find_opt n.names v with
  | Some name -> name
  | None when n.plain -> plain_name n v
  | None ->
      let one_of = if row then None else one_of n v in
      (* A word (?log, number) is numbered from its second use; letters run on. *)
      let pool, word =
        match (v, one_of, n.constr_of v) with
        | Unknown (_, state), _, _ ->
            let i = Option.fold (String.rindex_opt state '/') ~none:0 ~some:succ in
            ("?" ^ String.sub state i (String.length state - i), true)
        | _, Some ts, _ -> (union n ts, true)
        | _, _, (None | Some (Asked (None, _))) ->
            ((if row then "rstuvwxyz" else "abcdefghijklmnopq"), false)
        | _, _, k -> (constr_name k, true)
      in
      let i = Option.value (Hashtbl.find_opt n.counts pool) ~default:0 in
      Hashtbl.replace n.counts pool (i + 1);
      let name =
        if word then
          if i = 0 then pool
          else
            (if one_of = None then pool else "(" ^ pool ^ ")")
            ^ string_of_int i
        else
          let round = i / String.length pool in
          String.make 1 pool.[i mod String.length pool]
          ^ if round = 0 then "" else string_of_int round
      in
      Hashtbl.replace n.names v name;
      name

(* A row left open: more keys may follow. *)
and row_tail n v = if n.plain then "..." else "| " ^ var_name n v true

and doc_with ?(given = false) n ty : Pretty.t =
  let doc_with ?(given = given) = doc_with ~given in
  let group opening items closing = Pretty.Group { opening; items; sep = " "; closing } in
  match ty with
  | (Var _ | Gen _) when n.plain && Hashtbl.find_opt n.names ty = None -> (
      (* A child of html shows as that html. *)
      match n.constr_of ty with
      | Some (Child h) -> doc_with n h
      | _ -> Text (plain_name n ty))
  | Var _ | Gen _ | Unknown _ -> Text (var_name n ty false)
  | (Con _ | Record _) when one_of n ty <> None -> Text (var_name n ty false)
  | Con (name, []) -> Text (n.shown name)
  | Con (name, args) -> (
      (* A vector's type is written like a vector: [Int]. *)
      match (name, args) with
      | "Vector", [ a ] -> group "[" [ doc_with n a ] "]"
      | k, [ (Var _ | Gen _) ] when n.plain && List.mem_assoc k constraints -> Text k
      | k, [ a ] when List.mem_assoc k constraints -> doc_with n a
      | "macro/Errors", _ -> Text (union n (each_error ty))
      | name, args ->
          group ("(" ^ n.shown name ^ " ") (Util.map_in_order (doc_with n) args) ")")
  | Fun (params, ret, e) ->
      let params = Util.map_in_order (doc_with ~given:(not given) n) params in
      group ("(" ^ fn_name given e ^ " ") (params @ [ doc_with n ret ]) ")"
  | Record row | ((Row_empty | Row_extend _) as row) ->
      let rec fields = function
        | Row_extend (_, Con ("macro/Maybe", _), rest) -> fields rest
        | Row_extend (key, field, rest) ->
            (* Sequenced: the namer must see the field before the rest of the row. *)
            let field = group (":" ^ key ^ " ") [ doc_with n field ] "" in
            let others, tail = fields rest in
            (field :: others, tail)
        | Row_empty -> ([], "")
        | (Var _ | Gen _) as v -> ([], row_tail n v)
        | other -> ([], "| " ^ Pretty.flat (doc_with n other))
      in
      let items, tail = fields row in
      let closing =
        if tail = "" then "}" else if items = [] then tail ^ "}" else " " ^ tail ^ "}"
      in
      Group { opening = "{"; items; sep = ", "; closing }

let show_with ?given n ty = Pretty.flat (doc_with ?given n ty)

(* Two types with the fields that match written …, to show where they differ:
   each run of matching fields is one …. *)
let rec differ ?(given = false) n a b =
  let differ ?(given = given) = differ ~given and show_with = show_with ~given in
  let rec join = function
    | [] -> ""
    | [ x ] -> x
    | "…" :: rest -> "… " ^ join rest
    | x :: rest -> x ^ ", " ^ join rest
  in
  let rec runs = function
    | None :: (None :: _ as rest) -> runs rest
    | None :: rest -> "…" :: runs rest
    | Some x :: rest -> x :: runs rest
    | [] -> []
  in
  let side row theirs =
    let field (k, t) =
      match List.assoc_opt k theirs with
      | Some u when u = t -> None
      | Some u -> Some (":" ^ k ^ " " ^ fst (differ n t u))
      | None -> Some (":" ^ k ^ " " ^ show_with n t)
    in
    let rest =
      match tail row with
      | Row_empty -> ""
      | (Var _ | Gen _) as t -> " " ^ row_tail n t
      | t -> " | " ^ show_with n t
    in
    "{" ^ join (runs (List.map field (fields row))) ^ rest ^ "}"
  in
  let call head parts =
    "(" ^ head ^ String.concat "" (List.map (( ^ ) " ") parts) ^ ")"
  in
  match (a, b) with
  | Record ra, Record rb ->
      let a = side ra (fields rb) in
      (a, side rb (fields ra))
  | Con (x, xs), Con (y, ys) when x = y && xs <> [] && List.length xs = List.length ys ->
      let parts = List.map2 (differ n) xs ys in
      let con parts =
        if x = "Vector" then "[" ^ String.concat " " parts ^ "]" else call (n.shown x) parts
      in
      (con (List.map fst parts), con (List.map snd parts))
  | Fun (ps, r, e), Fun (qs, s, f) when List.length ps = List.length qs ->
      let parts = List.map2 (differ ~given:(not given) n) ps qs in
      let parts = parts @ [ differ n r s ] in
      ( call (fn_name given e) (List.map fst parts),
        call (fn_name given f) (List.map snd parts) )
  | _ ->
      let a = show_with n a in
      (a, show_with n b)

let show_scheme ?plain ?shown ?width ?col (s : scheme) =
  let constr_of = function
    | Gen i when i < Array.length s.vars -> s.vars.(i)
    | _ -> None
  in
  let n = namer ?plain ~constr_of ?shown () in
  Pretty.render ?width ?col (doc_with n s.ty)

(* The same type, as a redefinition keeps it. The fixed-width types a
   function's literals rule out are part of it, though they do not print, as
   are the maps written out and what its functions act through. *)
let same a b =
  let constraints s = s.vars in
  let ruled_out s =
    List.filter_map
      (fun (g, (lo, hi)) ->
        let out (f : Num.fixed) =
          let min, max = Num.range f in
          Z.lt lo min || Z.gt hi max
        in
        match List.filter out Num.fixed with [] -> None | fs -> Some (g, fs))
      s.holds
  in
  (* Two names' unknowns print alike, and a key a map may lack doesn't. *)
  let rec unknowns = function
    | Unknown (u, _) -> [ string_of_int u ]
    | Con (_, ts) -> List.concat_map unknowns ts
    | Fun (ps, r, _) -> List.concat_map unknowns (r :: ps)
    | Record r -> unknowns r
    | Row_extend (k, Con ("macro/Maybe", _), r) -> k :: unknowns r
    | Row_extend (_, t, r) -> unknowns t @ unknowns r
    | _ -> []
  in
  let rec effects = function
    | Fun (ps, r, e) -> e :: List.concat_map effects (r :: ps)
    | Con (_, ts) -> List.concat_map effects ts
    | Record r -> effects r
    | Row_extend (_, t, r) -> effects t @ effects r
    | _ -> []
  in
  let shared s =
    let all = effects s.ty in
    let first e = if e = acts || e = plain then None else List.find_index (( = ) e) all in
    List.map (fun e -> (first e, if first e = None then e else unit)) all
  in
  show_scheme a = show_scheme b
  && shared a = shared b
  && ruled_out a = ruled_out b
  && constraints a = constraints b
  && unknowns a.ty = unknowns b.ty

(* Whether some Result in [t] has an error of several types... *)
let mixed t =
  let one n ts = if n = "macro/Errors" then unit else Con (n, ts) in
  map_type ~con:one Fun.id t <> t

(* ...or some other part of a value of type [t] has several. *)
let rec misplaced = function
  | Con ("Result", [ t; e ]) -> List.exists misplaced (t :: each_error e)
  | Con ("macro/Errors", _) -> true
  | Con (_, ts) -> List.exists misplaced ts
  | Record r -> misplaced r
  | Row_extend (_, t, r) -> misplaced t || misplaced r
  | _ -> false

(* Whether a value of type [t] may hold a failure: a Result, also inside a
   vector, an Option, a map or another type's arguments. A function or a task
   holds none yet. *)
let rec holds_result = function
  | Con ("Result", _) -> true
  | Con ("Task", _) | Fun _ -> false
  | Con (_, ts) -> List.exists holds_result ts
  | Record row -> holds_result row
  | Row_extend (_, t, rest) -> holds_result t || holds_result rest
  | _ -> false

(* Whether a value of type [t] may hold a function: a function, or a task,
   which holds the functions that run it. *)
let rec holds_fn = function
  | Con ("Task", _) | Fun _ -> true
  | Con (_, ts) -> List.exists holds_fn ts
  | Record row -> holds_fn row
  | Row_extend (_, t, rest) -> holds_fn t || holds_fn rest
  | _ -> false
