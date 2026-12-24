(* Missing and unreachable match clauses, after Maranget, "Warnings for pattern
   matching" (2007). A pattern is a wildcard or a constructor with arguments;
   literals and vector lengths are constructors of types that never run out, and
   a map is the only one of its type, its arguments what it has at [keys]. *)

type pat = W | C of string * pat list

(* [plain]: a part that a macro wrote is a wildcard. *)
let rec of_ast ?(plain = false) keys (p : Ast.pattern) =
  let of_ast = of_ast ~plain keys in
  match p.pat with
  | PWild | PVar _ -> W
  | _ when plain && p.made -> W
  | PInt n -> C (Z.to_string n, [])
  (* 2.0 is 2, and -0.0 is 0, as = compares them. *)
  | PFloat f when Float.is_integer f -> C (Z.to_string (Z.of_float f), [])
  | PFloat f -> C (Util.float_to_string f, [])
  | PStr s -> C ("\"" ^ Value.escape s ^ "\"", [])
  | PBool b -> C (string_of_bool b, [])
  | PCtor (name, args) -> C (name, List.map of_ast args)
  | PVector ps -> C ("[" ^ string_of_int (List.length ps) ^ "]", List.map of_ast ps)
  | PMap { parts; _ } ->
      let at k = Option.fold (List.assoc_opt k parts) ~none:W ~some:of_ast in
      C ("{" ^ String.concat " " keys, List.map at keys)

let keys (patterns : Ast.pattern list) =
  let rec keys (p : Ast.pattern) =
    match p.pat with
    | PCtor (_, ps) | PVector ps -> List.concat_map keys ps
    | PMap { parts; _ } -> List.concat_map (fun (k, p) -> k :: keys p) parts
    | _ -> []
  in
  List.sort_uniq compare (List.concat_map keys patterns)

(* A row for each pattern: they have the same keys. *)
let rows patterns =
  let keys = keys patterns in
  List.map (fun p -> [ of_ast keys p ]) patterns

let rec show = function
  | W -> "_"
  | C (k, args) when k.[0] = '{' ->
      let keys = String.split_on_char ' ' (String.sub k 1 (String.length k - 1)) in
      let part k = function W -> "" | p -> ":" ^ k ^ " " ^ show p ^ " " in
      "{" ^ String.concat "" (List.map2 part keys args) ^ "| _}"
  | C (k, args) when k.[0] = '[' -> "[" ^ String.concat " " (List.map show args) ^ "]"
  | C (k, []) -> k
  | C (k, args) -> "(" ^ k ^ " " ^ String.concat " " (List.map show args) ^ ")"

let wilds n = List.init n (fun _ -> W)

let rec split n l =
  if n = 0 then ([], l)
  else
    match l with
    | x :: rest ->
        let a, b = split (n - 1) rest in
        (x :: a, b)
    | [] -> ([], [])

let rebuild k n witness =
  let args, rest = split n witness in
  C (k, args) :: rest

let specialize k n rows =
  List.filter_map
    (function
      | C (k', args) :: rest -> if k' = k then Some (args @ rest) else None
      | W :: rest -> Some (wilds n @ rest)
      | [] -> None)
    rows

(* A value matched by [q] but by none of [rows], if one exists. [signature k]
   lists every constructor of k's type, when there are finitely many. *)
let rec useful signature rows q =
  match q with
  | [] -> if rows = [] then Some [] else None
  | C (k, args) :: qs ->
      let n = List.length args in
      Option.map (rebuild k n) (useful signature (specialize k n rows) (args @ qs))
  | W :: qs -> (
      let heads =
        List.sort_uniq compare
          (List.filter_map
             (function C (k, a) :: _ -> Some (k, List.length a) | _ -> None)
             rows)
      in
      let all =
        match heads with
        | (k, _) :: _ when k.[0] = '{' -> Some heads
        | (k, _) :: _ -> signature k
        | [] -> None
      in
      match all with
      | Some all when List.for_all (fun c -> List.mem c heads) all ->
          List.find_map
            (fun (k, n) ->
              Option.map (rebuild k n)
                (useful signature (specialize k n rows) (wilds n @ qs)))
            all
      | _ ->
          let default =
            List.filter_map (function W :: rest -> Some rest | _ -> None) rows
          in
          let missing =
            match Option.bind all (List.find_opt (fun c -> not (List.mem c heads))) with
            | Some (k, n) -> C (k, wilds n)
            | None -> W
          in
          Option.map (fun w -> missing :: w) (useful signature default qs))

(* The values that both match, if there are any. *)
let rec both a b =
  match (a, b) with
  | W, p | p, W -> Some p
  | C (k, ps), C (l, qs) when k = l ->
      let parts = List.filter_map Fun.id (List.map2 both ps qs) in
      if List.compare_lengths parts ps = 0 then Some (C (k, parts)) else None
  | _ -> None

(* Why a clause, [row], never takes the value written in its match, after [rows]. *)
let never ~named signature rows written row =
  let seen = "the value matched is " ^ show (named written) in
  match both written row with
  | _ when written = W -> None
  | None -> Some seen
  | Some q when useful signature rows [ q ] = None ->
      Some (seen ^ ", which the clauses before it already match")
  | _ -> None

(* [clauses]: whose patterns these are: a match's, a with's, which take what
   its steps don't match, or a file's handlers', which take its messages.
   [written]: what a match says of its value. [named]: what is missing, as the message
   shows it. *)
let check ?(clauses = `Match) ?written ?(named = Fun.id) signature
    (patterns : Ast.pattern list) span =
  let why =
    match clauses with
    | `With -> "with"
    | `Handlers -> "messages"
    | `Match -> "patterns"
  in
  let fail span message note =
    Diagnostic.fail (Diagnostic.make ~why Type span message |> Diagnostic.note note)
  in
  let known plain = Option.fold written ~none:W ~some:(of_ast ~plain (keys patterns)) in
  let own = known true in
  let rows =
    List.fold_left2
      (fun rows (p : Ast.pattern) row ->
        if useful signature rows row = None then
          if clauses = `Handlers then
            fail p.pat_span "this on can never run"
              "an on before it already takes every message it would"
          else
            fail p.pat_span "this clause can never match"
              "the clauses before it already match every value it would";
        if not p.made then
          never ~named signature rows own (List.hd row)
          |> Option.iter (fail p.pat_span "this clause can never match");
        rows @ [ row ])
      [] patterns (rows patterns)
  in
  match (useful signature rows [ known false ], clauses) with
  | Some (w :: _), `With ->
      fail span "this step may give an error that no clause takes"
        ("missing: " ^ show (named w) ^ " (add a clause for it)")
  | Some (w :: _), `Handlers ->
      fail span "the file's handlers don't take every message"
        ("missing: " ^ show (named w) ^ " (add an on for it)")
  | Some (w :: _), `Match ->
      fail span "this match does not handle every case"
        ("missing: " ^ show (named w) ^ " (add a clause for it, or end with a _ clause)")
  | _ -> ()
