(* Vastra → OCaml source, for `vastra build`. The input is a session's trace:
   every form the type checker accepted (the prelude, required modules, the
   program), in order. The output links with this library and behaves like
   `vastra run` (or, with [show], like `vastra FILE`).

   A value is held as OCaml's own type for it where the checker knows its type
   (a Float as a float, a map of known keys as an OCaml record, a vector of
   Floats as a float array), and as the runtime's Value.t elsewhere: natives,
   tasks, constructors. The two meet through conversions. A generic function
   gets a copy for each set of types a use gives it, so most code knows them.

   Functions defined once become OCaml functions called directly (OCaml then
   does the tail calls); names the program redefines become reference cells,
   so late binding still holds. *)

open Ast

exception Unsupported of string * Reader.span

let p = Printf.sprintf

let mangle s =
  String.concat ""
    (List.map
       (fun c ->
         match c with
         | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> String.make 1 c
         | c -> p "_%02x" (Char.code c))
       (List.of_seq (String.to_seq s)))

(* A written type's description, as the program carries it. *)
let shape (s : Shape.t) =
  p "(Marshal.from_string %S 0 : Shape.t)" (Marshal.to_string s [])

let local n = "l_" ^ mangle n
let direct n = "f_" ^ mangle n
let told v = "t" ^ string_of_int v (* a type a generic function is told *)

(* A function generic over number waits for the types it is used at. *)
let generic (fn : expr) code =
  match fn.typed with
  | Generic (vars, _) ->
      p
        "(Value.Generic (function [ %s ] -> %s | _ -> Rt.internal \"wrong number of \
         types\"))"
        (String.concat "; " (List.map told vars))
        code
  | _ -> code

(* Where the code in a function finds the type it is told for [v]. *)
let hidden v = "'" ^ string_of_int v
(* A type, as the program carries it; [env] says which it is told. *)
let rec type_code env (t : Types.t) =
  let each ts = "[ " ^ String.concat "; " (List.map (type_code env) ts) ^ " ]" in
  match t with
  | Var v when List.mem_assoc (hidden v) env -> p "(Ast.type_told %s)" (told v)
  | Var v -> p "(Types.Var %d)" v
  | Gen i -> p "(Types.Gen (%d))" i
  | Con (c, ts) -> p "(Types.Con (%S, %s))" c (each ts)
  | Fun (ps, r, e) ->
      p "(Types.Fun (%s, %s, %s))" (each ps) (type_code env r) (type_code env e)
  | Record r -> p "(Types.Record %s)" (type_code env r)
  | Row_empty -> "Types.Row_empty"
  | Row_extend (k, t, r) ->
      p "(Types.Row_extend (%S, %s, %s))" k (type_code env t) (type_code env r)
  | Unknown (u, name) -> p "(Types.Unknown (%d, %S))" u name

(* The map a named one that holds itself is, for a match on types. *)
let shapes types =
  let shape (n, (d : Infer.typedef)) =
    match d.shape with
    | Some t when d.holds_itself ->
        [ p "%S -> Some (Types.given args %s)" n (type_code [] t) ]
    | _ -> []
  in
  let each = List.concat_map shape (Infer.Env.bindings types) @ [ "_ -> None" ] in
  p "let shape n args = match n with %s\n" (String.concat " | " each)

(* Small enough for an int on every target (js_of_ocaml's ints have 32 bits). *)
let z n =
  if Z.numbits n < 31 then p "(Z.of_int (%d))" (Z.to_int n)
  else p "(Z.of_string %S)" (Z.to_string n)

(* Zarith keeps an Int that fits an OCaml int as one: the printed program
   takes that case itself, with no call, and leaves the rest to Zarith. *)
let small_ints =
  {|let[@inline] z_small (a : Z.t) = Obj.is_int (Obj.repr a)
let[@inline] z_int (a : Z.t) : int = Obj.magic a
let[@inline] z_of (a : int) : Z.t = Obj.magic a
let[@inline] z_lt a b = if z_small a && z_small b then z_int a < z_int b else Z.lt a b
let[@inline] z_gt a b = if z_small a && z_small b then z_int a > z_int b else Z.gt a b
let[@inline] z_leq a b = if z_small a && z_small b then z_int a <= z_int b else Z.leq a b
let[@inline] z_geq a b = if z_small a && z_small b then z_int a >= z_int b else Z.geq a b
let[@inline] z_equal a b =
  if z_small a && z_small b then z_int a = z_int b else Z.equal a b
let[@inline] z_add a b =
  if z_small a && z_small b then
    let s = z_int a + z_int b in
    if (s lxor z_int a) land (s lxor z_int b) >= 0 then z_of s else Z.add a b
  else Z.add a b
let[@inline] z_sub a b =
  if z_small a && z_small b then
    let s = z_int a - z_int b in
    if (z_int a lxor z_int b) land (s lxor z_int a) >= 0 then z_of s else Z.sub a b
  else Z.sub a b
let[@inline] z_half a = z_small a && z_int a > -0x40000000 && z_int a < 0x40000000
let[@inline] z_int32 a = z_small a && z_int a > -0x80000000 && z_int a < 0x80000000
let[@inline] z_mul a b =
  if z_half a && z_half b then z_of (z_int a * z_int b) else Z.mul a b
let[@inline] z_index i n =
  if z_small i then (let i = z_int i in if i >= 0 && i < n then i else -1) else -1
let[@inline] z_to_float a = if z_small a then float_of_int (z_int a) else Z.to_float a
let[@inline] z_div a k = if z_small a then z_of (z_int a / k) else Z.div a (Z.of_int k)
(* The quot of a number that may be negative; k isn't 0. *)
let[@inline] ediv a k = if a < 0 then (a + 1) / k - (if k > 0 then 1 else -1) else a / k
let[@inline] z_ediv a k =
  if z_small a then z_of (ediv (z_int a) k) else Z.ediv a (Z.of_int k)
let[@inline] z_erem a k =
  if z_small a then (let x = z_int a mod k in z_of (if x < 0 then x + abs k else x))
  else Z.erem a (Z.of_int k)
let[@inline] z_logand a b =
  if z_small a && z_small b then z_of (z_int a land z_int b) else Z.logand a b
let[@inline] z_logor a b =
  if z_small a && z_small b then z_of (z_int a lor z_int b) else Z.logor a b
let[@inline] z_logxor a b =
  if z_small a && z_small b then z_of (z_int a lxor z_int b) else Z.logxor a b
let[@inline] z_shift_right a k =
  if z_small a then z_of (z_int a asr (if k < 63 then k else 63)) else Z.shift_right a k
let[@inline] z_shift_left a k =
  if z_small a && k < 63 && (z_int a lsl k) asr k = z_int a then z_of (z_int a lsl k)
  else Z.shift_left a k
(* A division whose numbers may both be 0. *)
let[@inline] divide a b = if b = 0. && a = 0. then 0. else a /. b
(* Float.max_num and min_num call C for the signs of equal floats: here equal
   zeros are added instead, negated for min, and only a NaN calls them. *)
let[@inline] max_num (x : float) y =
  if x > y then x else if y > x then y
  else if x = y then (if x = 0. then x +. y else x) else Float.max_num x y
let[@inline] min_num (x : float) y =
  if x < y then x else if y < x then y
  else if x = y then (if x = 0. then -.(-.x -. y) else x) else Float.min_num x y
(* OCaml rounds a float to 32 bits only through C, a call each way, or through
   a float32 Bigarray: here a cell, the main domain's while no par/ part runs
   and each domain's own while one does. *)
let single_cell = Bigarray.Array1.create Bigarray.float32 Bigarray.c_layout 1
let single_cells =
  Domain.DLS.new_key (fun () ->
      Bigarray.Array1.create Bigarray.float32 Bigarray.c_layout 1)
let[@inline] float_single (x : float) =
  let c =
    if Atomic.get Rt.shared = 0 then single_cell else Domain.DLS.get single_cells
  in
  Bigarray.Array1.unsafe_set c 0 x;
  Bigarray.Array1.unsafe_get c 0
let bytes_of a =
  Bytes.init (Array.length a) (fun i -> Char.unsafe_chr (Array.unsafe_get a i))
let ints_of b = Array.init (Bytes.length b) (fun i -> Char.code (Bytes.unsafe_get b i))
(* What an array holds until a loop writes each element: never read, and never
   in an array of Floats, which OCaml lays out apart. *)
let unset () = Obj.magic 0

|}

(* Printed where a program uses them. *)
let int_bounds =
  {|(* The Int an Int x within 2^53, which a Float holds exactly, is compared with
   in place of Float f: x > f just when x > int_down max_int f, x <= f just when
   x <= int_down min_int f, and int_up for < and >=. Past 2^60 every such x is
   on one side; [nan], past them all, fails each test as NaN does. *)
let[@inline] int_down nan (f : float) =
  if f >= 0x1p60 then max_int
  else if f > -0x1p60 then
    (let t = int_of_float f in if float_of_int t > f then t - 1 else t)
  else if f = f then min_int else nan
let[@inline] int_up nan (f : float) =
  if f >= 0x1p60 then max_int
  else if f > -0x1p60 then
    (let t = int_of_float f in if float_of_int t < f then t + 1 else t)
  else if f = f then min_int else nan
|}

(* Where no par/ part can run, the main domain's cell alone: a loop that rounds
   tests no domain, and makes no call that sends its values to the stack. *)
let one_cell =
  {|let[@inline] float_single (x : float) =
  Bigarray.Array1.unsafe_set single_cell 0 x;
  Bigarray.Array1.unsafe_get single_cell 0

|}

(* A whole number of a known type is a constant; of a type a generic function
   is told, it is made from that type. *)
let literal t n =
  match t with
  | Known Num.Int -> p "(Value.Int %s)" (z n)
  | Known Num.Float -> p "(Value.Float (%h))" (Z.to_float n)
  | Known (Fixed f) ->
      p "(Value.Fixed (Num.%s, (%ldl)))" (Num.name (Fixed f)) (Num.of_z f n)
  | Hidden v -> p "(Value.literal %s %s)" (told v) (z n)
  | Other _ -> Rt.internal "a literal of a type that is no number's"

(* A global's name without its version (see Session.key). *)
let unversioned n = List.hd (String.split_on_char ' ' n)

type global =
  | Direct of int
  (* a function with this many parameters *)
  | Plain
  | Cell

(* How each global is reached in the generated code. *)
let globals entries =
  let counts = Hashtbl.create 64 in
  let add n how =
    Hashtbl.replace counts n
      (match Hashtbl.find_opt counts n with Some _ -> Cell | None -> how)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn l; _ }; _ } ->
          add name.name (Direct (List.length l.params))
      | Def { name; _ } | Native { name; _ } -> add name.name Plain
      | Ns { name; imports; _ } ->
          List.iter (fun (i : Ast.import) -> add (name ^ "/" ^ i.local) Plain) imports
      | Type { ctors; _ } -> List.iter (fun c -> add c.ctor_name Plain) ctors
      | _ -> ())
    entries;
  (* A name set! changes is a cell. *)
  List.iter (fun n -> Hashtbl.replace counts n Cell) (Rewrite.changed entries);
  (* So is a function used above its definition, by a function it uses too:
     it is filled where it is defined. *)
  let later = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with Def { name; _ } -> Hashtbl.replace later name.name () | _ -> ())
    entries;
  List.iter
    (fun (top, _, _) ->
      let own = match top with Def { name; _ } -> name.name | _ -> "" in
      let uses = function
        | Def { value = e; _ } | Expr e | On { handler = e; _ } -> references e
        | View { place; draw; _ } -> references place @ references draw
        | _ -> []
      in
      List.iter
        (fun n -> if n <> own && Hashtbl.mem later n then Hashtbl.replace counts n Cell)
        (uses top);
      Hashtbl.remove later own)
    entries;
  counts

(* The globals the program's top-level expressions use, directly or not: only
   these are compiled (macro helpers, for instance, are not needed at run time). *)
let needed ?(roots = []) entries =
  let bodies = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value; _ } -> Hashtbl.add bodies name.name value
      | _ -> ())
    entries;
  let seen = Hashtbl.create 64 in
  let rec visit n =
    if not (Hashtbl.mem seen n) then (
      Hashtbl.add seen n ();
      List.iter (fun v -> List.iter visit (references v)) (Hashtbl.find_all bodies n))
  in
  List.iter
    (fun (top, _, shown) ->
      match top with
      | Expr e when shown || Ast.acts e -> List.iter visit (references e)
      | On { handler = e; _ } -> List.iter visit (references e)
      | View { place; draw; _ } -> List.iter visit (references place @ references draw)
      (* A definition that runs a task or changes the state runs, even if nothing
         uses its name. *)
      | Def { name; value; _ } when Ast.acts value -> visit name.name
      | _ -> ())
    entries;
  List.iter visit roots;
  seen

(* How the printed OCaml holds a value: as the runtime's Value.t, which natives,
   tasks and constructors take, or as OCaml's own type, where the checker knows
   the value's type. *)
type rep =
  | RValue
  | RInt (* Z.t *)
  | RSmall (* an Int the ranges keep a safe integer: an OCaml int *)
  | RFloat
  | RBool
  | RStr
  | RUnit
  | RFixed of Num.fixed (* an int, with the bits Num.wrap keeps *)
  | RArray of rep (* a vector *)
  | RByte (* an Int from 0 to 255, as a vector of them holds it: in a byte *)
  | RRecord of int (* a record type the printed program declares *)
  | RVariant of int (* a type with constructors, at its arguments' types *)
  | RFn of rep list * rep (* curried; one with no parameters takes () *)

let num_rep : Num.t -> rep = function
  | Int -> RInt
  | Float -> RFloat
  | Fixed f -> RFixed f

let fixed_int f x =
  if f = Num.U32 then Int32.to_int x land 0xFFFF_FFFF else Int32.to_int x

(* [code], an int, kept to the bits of [f]. *)
let wrap f code =
  match (f : Num.fixed) with
  | U8 -> p "(%s land 0xFF)" code
  | U16 -> p "(%s land 0xFFFF)" code
  | U32 -> p "(%s land 0xFFFF_FFFF)" code
  | I8 -> p "((%s lsl 55) asr 55)" code
  | I16 -> p "((%s lsl 47) asr 47)" code
  | I32 -> p "((%s lsl 31) asr 31)" code

let rec closed = function
  | Types.Row_extend (_, Con ("macro/Maybe", _), _) -> false
  | Row_extend (_, _, r) -> closed r
  | Row_empty -> true
  | _ -> false

let params xs = if xs = [] then "()" else String.concat " " xs
let call f args = p "(%s %s)" f (params args)

(* What writing small functions out leaves, made plain: a let's value that is
   itself a let gives its names first; a match on a name a let gave just
   before, used nowhere else, matches the value; and a map a let names and
   only reads by its keys is its fields, each named, never built. *)
let rec occurrences x (e : expr) =
  (match e.kind with Var n when n = x -> 1 | _ -> 0)
  + List.fold_left (fun k c -> k + occurrences x c) 0 (Ast.children e)

(* [into] g j: whether x may also be passed to g as its parameter j. *)
let rec only_keys ?(into = fun _ _ -> false) x (e : expr) =
  match e.kind with
  | Get { record = { kind = Var n; _ }; _ }
  | Read { target = { kind = Var n; _ }; path = [ Key _ ] } when n = x -> true
  | Var n -> n <> x
  (* map_children leaves these alone, so x may not be in them. *)
  | Update _ | Change _ | Send _ | Par_let _ | Task_of _ | Await _ | Run _ | Quasi _ ->
      occurrences x e = 0
  | Call { func = { kind = Var g; _ }; args }
    when Option.fold ~none:false ~some:(into g) (Rewrite.only_one (Rewrite.is_var x) args)
    ->
      List.for_all (only_keys ~into x)
        (List.filter (fun a -> not (Rewrite.is_var x a)) args)
  | _ -> List.for_all (only_keys ~into x) (Ast.children e)

let rec fields_of x names (e : expr) =
  match e.kind with
  | Get { record = { kind = Var n; _ }; key }
  | Read { target = { kind = Var n; _ }; path = [ Key (key, _) ] }
    when n = x ->
      { e with kind = Var (List.assoc key names) }
  | _ -> Rewrite.map_children (fields_of x names) e

(* The keys [e] sets on [x], in order, if it is [x] or (set (set x :a v) :b w). *)
let rec sets_on x (e : expr) =
  match e.kind with
  | Var n when n = x -> Some []
  | Set { target; path = [ Key (k, _) ]; value } ->
      Option.map (fun s -> s @ [ (k, value) ]) (sets_on x target)
  | _ -> None

(* Whether [x] is read in [e] only by its keys, and given whole only at [e]'s
   ends, as itself or with some of [keys] set: (if c x (set x :k v)), or at
   the ends of a let's value whose name is only read by its keys. *)
let rec at_ends x keys (e : expr) =
  match (e.kind, sets_on x e) with
  | _, Some s -> List.for_all (fun (k, v) -> List.mem k keys && only_keys x v) s
  | Let { bindings = [ (b, v) ]; body; how = Names | Changes }, _ ->
      b.name <> x
      && (only_keys x v || (only_keys b.name body && at_ends x keys v))
      && at_ends x keys body
  | If { condition; then_branch; else_branch }, _ ->
      only_keys x condition && at_ends x keys then_branch && at_ends x keys else_branch
  | _ -> only_keys x e

(* [e] with [x]'s keys read from [names], and at each end that gave [x] a map of
   them, of [x]'s [fields], with the keys the end sets named first, in order. *)
let rec ended x names fields (e : expr) =
  let go = ended x names fields and keys = fields_of x names in
  match (e.kind, sets_on x e) with
  | _, Some s ->
      let s = List.map (fun (k, v) -> (k, Rewrite.made_name k, keys v)) s in
      let field (k, (v : expr)) =
        match List.find_opt (fun (k', _, _) -> k' = k) (List.rev s) with
        | Some (_, n, set) -> (k, { set with kind = Var n })
        | None -> (k, { v with kind = Var (List.assoc k names) })
      in
      Rewrite.let_
        (List.map (fun (_, n, v) -> (Rewrite.binding_of v n, v)) s)
        { e with kind = Record (List.map field fields) }
  | Let { bindings = [ (b, v) ]; body; how = (Names | Changes) as how }, _ ->
      let v = if only_keys x v then keys v else go v in
      { e with kind = Let { bindings = [ (b, v) ]; body = go body; how } }
  | If { condition; then_branch; else_branch }, _ ->
      let then_branch = go then_branch and else_branch = go else_branch in
      { e with kind = If { condition = keys condition; then_branch; else_branch } }
  | _ -> keys e

(* Written out whole, as [] or {:a 1}: the same whenever it is made. *)
let rec written (e : expr) =
  match e.kind with
  | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ -> true
  | Vector es -> List.for_all written es
  | Record fs -> List.for_all (fun (_, v) -> written v) fs
  | _ -> false

(* Natives that give a value for any arguments, change nothing and never fail. *)
let total_natives =
  [ "+"; "-"; "*"; "/"; "inc"; "dec"; "macro/negate"; "abs"; "min"; "max"; "floor";
    "ceil"; "round"; "truncate"; "sqrt"; "float/single"; "to-int"; "to-float"; "<";
    ">"; "<="; ">="; "="; "not"; "bit/and"; "bit/or"; "bit/xor"; "to-u8"; "to-u16";
    "to-u32"; "to-i8"; "to-i16"; "to-i32" ]

(* What gives its value whenever it is made, changing nothing: names, literals,
   keys, maps and vectors of them, and those natives, called by a program that
   doesn't define them; ifs, lets and matches of those too, as the checker
   leaves no value a match's clauses miss. *)
let rec total ~own (e : expr) =
  (match e.kind with
  | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ | Var _ | Get _ | Read _
  | If _ | Record _ | Vector _ | Match _ | Let { how = Names; _ } ->
      true
  | Call { func = { kind = Var f; _ }; _ } -> List.mem f total_natives && not (own f)
  | _ -> false)
  && List.for_all
       (fun (c : expr) -> match c.kind with Var _ -> true | _ -> total ~own c)
       (Ast.children e)

(* Whether [e] names [n] anywhere, even where another binding of [n] hides
   it: as a reason not to move a let, the stricter answer is safe. *)
let mentions = Rewrite.mentions

(* A let that only one branch of the if after it reads, through other lets,
   moved into that branch: there, the ranges know what the if found. Only
   what is [total] moves, past what is total. *)
let rec sunk ~own ((b : binding), v) (body : expr) =
  let place e =
    match sunk ~own (b, v) e with
    | Some e -> e
    | None -> { e with kind = Let { bindings = [ (b, v) ]; body = e; how = Names } }
  in
  match body.kind with
  | If { condition; then_branch; else_branch }
    when total ~own condition && not (mentions b.name condition) -> (
      match (mentions b.name then_branch, mentions b.name else_branch) with
      | true, true -> None
      | true, false ->
          let then_branch = place then_branch in
          Some { body with kind = If { condition; then_branch; else_branch } }
      | false, _ ->
          let else_branch = place else_branch in
          Some { body with kind = If { condition; then_branch; else_branch } })
  (* Read only by the next let's value, inside it: made there. *)
  | Let { bindings = [ (c, w) ]; body = inner; how = Names }
    when c.name <> b.name && mentions b.name w
         && (not (mentions b.name inner))
         && not (mentions c.name v) ->
      Option.map
        (fun w ->
          { body with kind = Let { bindings = [ (c, w) ]; body = inner; how = Names } })
        (sunk ~own (b, v) w)
  | Let { bindings = [ (c, w) ]; body = inner; how = Names }
    when c.name <> b.name && total ~own w
         && (not (mentions b.name w))
         && not (mentions c.name v) ->
      Option.map
        (fun inner ->
          { body with kind = Let { bindings = [ (c, w) ]; body = inner; how = Names } })
        (sunk ~own (b, v) inner)
  | _ -> None

(* Whether [x], parameter [i] of [self], is only read by key, given back, or
   passed back to self as itself, an if of those, a record written out, or
   what a loop gives that takes it as its parameter j where [into] g j, as it
   is at least once, and the other values passed back don't read it. *)
let passed_back ~into self i x body =
  let rebuilt = ref false in
  let rec go arg (e : expr) =
    match e.kind with
    | Var n -> (not arg) || n = x
    | If { condition; then_branch; else_branch } ->
        only_keys x condition && go arg then_branch && go arg else_branch
    | Let { bindings; body; how } when how <> Recursive || not arg ->
        List.for_all (fun (_, v) -> only_keys x v) bindings && go arg body
    | Record fs when arg ->
        rebuilt := true;
        List.for_all (fun (_, v) -> only_keys x v) fs
    (* Its other arguments are worked out before it starts. *)
    | Call { func = { kind = Var g; _ }; args } when arg -> (
        match Rewrite.only_one (Rewrite.is_var x) args with
        | Some j when into g j && List.for_all (only_keys x) (Rewrite.without j args) ->
            rebuilt := true;
            true
        | _ -> false)
    | Call { func = { kind = Var n; _ }; args } when n = self && not arg ->
        List.for_all Fun.id
          (List.mapi
             (fun j a -> if j = i then go true a else not (Rewrite.mentions x a))
             args)
    | _ -> (not arg) && only_keys x e
  in
  (not (Rewrite.rebinds x body)) && go false body && !rebuilt

let rec plainer ~own (e : expr) =
  let plainer = plainer ~own in
  let e = Rewrite.map_children plainer e in
  let let_ (b, v) body =
    { e with kind = Let { bindings = [ (b, v) ]; body; how = Names } }
  in
  match e.kind with
  (* A set binds its name again: a new name tells the two apart, so the map
     it replaces can be its fields. *)
  | Let { bindings = [ (b, v) ]; body; how = Changes } when b.name.[0] <> '#' ->
      let n = Rewrite.made_name b.name in
      let renamed = [ (b.name, fun (x : expr) -> { x with kind = Var n }) ] in
      let body = Rewrite.renamed Fun.id renamed body and b = { b with name = n } in
      plainer { e with kind = Let { bindings = [ (b, v) ]; body; how = Changes } }
  | Let { bindings = first :: (_ :: _ as rest); body; how = Names } ->
      plainer (let_ first { e with kind = Let { bindings = rest; body; how = Names } })
  | Let
      {
        bindings =
          [
            ( b,
              {
                kind = Let { bindings = [ (ib, iv) ]; body = ib_body; how = Names };
                _;
              } );
          ];
        body;
        how = Names;
      }
    when ib.name <> b.name && not (List.mem ib.name (Rewrite.free body)) ->
      plainer (let_ (ib, iv) (let_ (b, ib_body) body))
  | Let
      {
        bindings = [ (b, v) ];
        body = { kind = Match { scrutinee = { kind = Var n; _ }; clauses }; _ } as m;
        how = Names;
      }
    when n = b.name && occurrences n m = 1 ->
      { m with kind = Match { scrutinee = v; clauses } }
  (* So with a value written out whole named between, as an inlined option/or
     names its default: what is matched is made after it. *)
  | Let
      {
        bindings = [ (b, v) ];
        body =
          {
            kind =
              Let
                {
                  bindings = [ (d, w) ];
                  body =
                    { kind = Match { scrutinee = { kind = Var n; _ }; clauses }; _ } as m;
                  how = Names;
                };
            _;
          } as inner;
        how = Names;
      }
    when n = b.name && d.name <> b.name && written w
         && occurrences n inner = 1
         && not (List.mem d.name (Rewrite.free v)) ->
      let_ (d, w) { m with kind = Match { scrutinee = v; clauses } }
  | Let { bindings = [ (b, { kind = Record fields; _ }) ]; body; how = Names }
    when only_keys b.name body
         && not (Rewrite.rebinds b.name body) ->
      let names =
        List.map (fun (k, _) -> (k, Rewrite.made_name (b.name ^ "-" ^ k))) fields
      in
      let body = fields_of b.name names body in
      List.fold_right
        (fun (k, (v : expr)) body ->
          let_ (Rewrite.binding_of v (List.assoc k names), v) body)
        fields body
  (* So with one also given whole at its ends: a map of the fields is made at
     each, once, where an end that sets keys made it twice. *)
  | Let { bindings = [ (b, { kind = Record fields; _ }) ]; body; how = Names }
    when at_ends b.name (List.map fst fields) body
         && not (Rewrite.rebinds b.name body) ->
      let names =
        List.map (fun (k, _) -> (k, Rewrite.made_name (b.name ^ "-" ^ k))) fields
      in
      List.fold_right
        (fun (k, (v : expr)) body ->
          let_ (Rewrite.binding_of v (List.assoc k names), v) body)
        fields (ended b.name names fields body)
  | Let { bindings = [ (b, v) ]; body; how = Names } when total ~own v -> (
      match sunk ~own (b, v) body with Some e -> e | None -> e)
  | If _ when not (passes e) -> threaded ~own e
  | _ -> e

(* An if on (not c), (or a b) or (and a b), as ifs on each in turn, where the
   branch it repeats is a name or a literal: a let one part reads can then be
   made where that part is tested. *)
and threaded ~own (e : expr) =
  let small (x : expr) =
    match x.kind with
    | Var _ | Int _ | Hex _ | Float _ | Bool _ | Str _ | Keyword _ -> true
    | _ -> false
  in
  let if_ c t f =
    threaded ~own { e with kind = If { condition = c; then_branch = t; else_branch = f } }
  in
  match e.kind with
  | If { condition = c; then_branch = x; else_branch = y } -> (
      match c.kind with
      | Call { func = { kind = Var "not"; _ }; args = [ c ] } when not (own "not") ->
          if_ c y x
      | If { condition = a; then_branch = { kind = Bool true; _ }; else_branch = b }
        when small x ->
          if_ a x (if_ b x y)
      | If { condition = a; then_branch = b; else_branch = { kind = Bool false; _ } }
        when small y ->
          if_ a (if_ b x y) y
      | _ -> e)
  | _ -> e

(* The Floats or Ints [c] tests, if it is the test within_tests makes: each
   below 2^31 and above -2^31. *)
let rec within_test (c : expr) =
  let compare (c : expr) =
    match c.kind with
    | Call { func = { kind = Var op; _ }; args = [ ({ kind = Var _; _ } as x); b ] } ->
        Some (op, x, b.kind)
    | _ -> None
  in
  let pair lt gt =
    match (compare lt, compare gt) with
    | Some ("<", x, Float a), Some (">", y, Float b)
      when x.kind = y.kind && a = 0x1p31 && b = -0x1p31 ->
        Some x
    | Some ("<", x, Int a), Some (">", y, Int b)
      when x.kind = y.kind && Z.to_float a = 0x1p31 && Z.to_float b = -0x1p31 ->
        Some x
    | _ -> None
  in
  match c.kind with
  | If { condition = lt; then_branch = t; else_branch = { kind = Bool false; _ } } -> (
      match t.kind with
      | If { condition = gt; then_branch = rest; else_branch = { kind = Bool false; _ } }
        -> (
          match (pair lt gt, within_test rest) with
          | Some x, Some xs -> Some (x :: xs)
          | _ -> None)
      | _ -> Option.map (fun x -> [ x ]) (pair lt t))
  | _ -> None

(* That test, each number's two compares as one of its size: NaN fails both. *)
let within_code print xs =
  let one (x : expr) =
    if x.typed = Type Types.float then p "Float.abs %s < 0x1p31" (print RFloat x)
    else p "z_int32 %s" (print RInt x)
  in
  String.concat " && " (List.map one xs)

(* The test within_test finds, at [e]: each of [xs], a name with an expression
   of its type, a Float or an Int, below 2^31 and above -2^31. *)
let within_tests (e : expr) xs =
  let node kind typed : expr = { e with kind; typed; origin = None } in
  let within (n, (x : expr)) =
    let num, bound =
      if x.typed = Type Types.float then (Num.Float, fun b -> node (Float b) x.typed)
      else (Num.Int, fun b -> node (Int (Z.of_float b)) (Literal (Known Num.Int)))
    in
    let compare op b =
      let args = [ { x with kind = Var n }; bound b ] in
      let t = Types.con (Num.name num) in
      let typed = Use ([ Known num ], Fun ([ t; t ], Types.bool, Types.plain)) in
      node (Call { func = node (Var op) typed; args }) (Type Types.bool)
    in
    [ compare "<" 0x1p31; compare ">" (-0x1p31) ]
  in
  let rec all = function
    | [ c ] -> c
    | c :: cs ->
        let no = node (Bool false) c.typed in
        node (If { condition = c; then_branch = all cs; else_branch = no }) c.typed
    | [] -> assert false
  in
  all (List.concat_map within xs)

(* [entries] with each of [copies], a copy of a function, right after it,
   calling itself. *)
let with_copies copies entries =
  let rec named f copy (e : expr) =
    match e.kind with
    | Var n when n = f -> { e with kind = Var copy }
    | _ -> Rewrite.map_children (named f copy) e
  in
  let copied (top, outcome, shown) =
    match top with
    | Def ({ name; value; _ } as d) ->
        let copy (c, f) =
          if f <> name.name then []
          else
            let value = named f c (Rewrite.renamed Fun.id [] value) in
            [ (Def { d with name = { name with name = c }; value }, outcome, false) ]
        in
        (* A copy the function itself calls, from under a test, comes before it,
           as OCaml needs. *)
        let before, after =
          List.partition (fun (c, _) -> List.mem c (Rewrite.free value)) copies
        in
        List.concat_map copy before
        @ ((top, outcome, shown) :: List.concat_map copy after)
    | _ -> [ (top, outcome, shown) ]
  in
  List.concat_map copied entries

(* An Int made from a Float the ranges can't bound is a Z.t, though the Float is
   nearly always within 2^31, where the Int fits an int. A let whose value turns
   such a Float into an Int is written twice: under the test that the Floats
   named there, and in the lets and body after it, are each within 2^31 either
   way, where the ranges then bound the Ints, and as it was for the rest. The
   entries so written, if any let is, and the copies made of [direct] functions
   for the parts under a test, each with its function. *)
let within_int ~direct range_of entries =
  let float : typed = Type (Types.con "Float") in
  let placed = ref false in
  let rec converted (e : expr) =
    match e.kind with
    | Fn _ -> []
    | Call { func = { kind = Var "to-int"; _ }; args = [ a ] }
      when a.typed = float && not (Ranges.safe (range_of e)) ->
        let rec floats (x : expr) =
          match x.kind with
          | Var n when x.typed = float && List.mem n (Rewrite.free a) -> [ (n, x) ]
          | Fn _ -> []
          | _ -> List.concat_map floats (Ast.children x)
        in
        floats a
    | _ -> List.concat_map converted (Ast.children e)
  in
  (* Those named outside [e], where a test can go before it. *)
  let outside e = List.filter (fun (n, _) -> List.mem n (Rewrite.free e)) (converted e) in
  let rec chain (e : expr) =
    match e.kind with
    | Let { bindings = [ (b, v) ]; body; how = Names } ->
        let names, uses = chain body in
        (b.name :: names, outside v @ uses)
    | _ -> ([], outside e)
  in
  (* The names of [e]'s lets whose values turn such a Float into an Int. *)
  let rec made (e : expr) =
    match e.kind with
    | Let { bindings = [ (b, v) ]; body; how = Names } ->
        (if converted v <> [] then [ b.name ] else []) @ made body
    | _ -> []
  in
  (* Where the test holds, a function of the program given one of those Ints, or
     a name made from one, is a copy of its own: its calls there bound them. *)
  let functions = Hashtbl.create 64 and copies = ref [] in
  List.iter
    (function
      | Def { name; value = { kind = Fn _; _ }; _ }, _, _ when direct name.name ->
          Hashtbl.replace functions name.name ()
      | _ -> ())
    entries;
  let rec ints test names (e : expr) =
    let ints = ints test in
    let from x = List.exists (fun n -> List.mem n names) (Rewrite.free x) in
    match e.kind with
    | Let { bindings = [ (b, v) ]; body; how = Names } when from v ->
        let body = ints (b.name :: names) body in
        { e with kind = Let { bindings = [ (b, ints names v) ]; body; how = Names } }
    | Call { func = { kind = Var f; _ } as func; args }
      when Hashtbl.mem functions f && List.exists from args ->
        let copy = p "%s#ints%d" f test in
        if not (List.mem_assoc copy !copies) then copies := (copy, f) :: !copies;
        let func = { func with kind = Var copy } in
        { e with kind = Call { func; args = List.map (ints names) args } }
    | _ -> Rewrite.map_children (ints names) e
  in
  let tests = ref 0 in
  let rec go guarded (e : expr) =
    let node kind typed = { e with kind; typed; origin = None } in
    let fresh (n, _) = not (List.mem n guarded) in
    match e.kind with
    | Let { bindings = [ (_, v) ]; how = Names; _ } when List.exists fresh (outside v) ->
        let names, uses = chain e in
        let tested =
          List.sort_uniq
            (fun (a, _) (b, _) -> compare a b)
            (List.filter (fun (n, x) -> fresh (n, x) && not (List.mem n names)) uses)
        in
        let guarded = List.map fst tested @ guarded in
        placed := true;
        incr tests;
        let test = !tests in
        let then_branch = ints test (made e) (Rewrite.map_children (go guarded) e) in
        node
          (If
             {
               condition = within_tests e tested;
               then_branch;
               else_branch = Rewrite.renamed Fun.id [] e;
             })
          e.typed
    | _ -> Rewrite.map_children (go guarded) e
  in
  let each (top, outcome, shown) =
    let top =
      match top with
      | Def ({ value = { kind = Fn l; _ } as v; _ } as d) ->
          Def { d with value = { v with kind = Fn { l with body = go [] l.body } } }
      | Def d -> Def { d with value = go [] d.value }
      | Expr e -> Expr (go [] e)
      | t -> t
    in
    (top, outcome, shown)
  in
  let entries = List.map each entries in
  if !placed then Some (with_copies !copies entries, !copies) else None

(* A loop's counter, and the end it counts to, are Z.t where the ranges can't
   bound where they start, though they nearly always start within 2^31. A call
   to a function that counts an Int by a step and compares it is written twice:
   under the test that where the counter starts, and the end it is compared
   with, are each within 2^31, calling a copy whose counter the ranges then
   bound, and as it was. The entries so written, if any call is, and the copies
   made, each with its function. *)
let within_loops ~direct range_of entries =
  (* Each function that counts, with the parameters to test: each counter, and
     the parameter it is compared with, where it calls itself with that as it
     is, or nothing where what it is compared with is already small. *)
  let counting = Hashtbl.create 16 in
  List.iter
    (function
      | Def { name; value = { kind = Fn l; _ }; _ }, _, _ when direct name.name ->
          let ps = List.map (fun (b : binding) -> b.name) l.params in
          let selves = Rewrite.self_args name.name l.body in
          let every i ok =
            selves <> []
            && List.for_all
                 (fun args -> List.length args = List.length ps && ok (List.nth args i))
                 selves
          in
          let counts i (a : expr) =
            match a.kind with
            | Call { func = { kind = Var ("+" | "-"); _ }; args = [ x; step ] } ->
                Rewrite.is_var (List.nth ps i) x
                && (match step.kind with Int _ -> true | _ -> false)
            | _ -> false
          in
          let rec compared (e : expr) =
            match e.kind with
            | Fn _ -> []
            | Call { func = { kind = Var ("<" | ">" | "<=" | ">="); _ }; args = [ a; b ] }
              ->
                [ (a, b); (b, a) ]
            | _ -> List.concat_map compared (Ast.children e)
          in
          let ends i (a, b) =
            match List.find_index (fun x -> Rewrite.is_var x b) ps with
            | _ when not (Rewrite.is_var (List.nth ps i) a) -> []
            | Some j when every j (Rewrite.is_var (List.nth ps j)) -> [ i; j ]
            | None when Ranges.safe (range_of b) -> [ i ]
            | _ -> []
          in
          let to_test i _ =
            if every i (counts i) then List.concat_map (ends i) (compared l.body) else []
          in
          let is = List.sort_uniq compare (List.concat (List.mapi to_test ps)) in
          if is <> [] then Hashtbl.replace counting name.name (List.length ps, is)
      | _ -> ())
    entries;
  (* The arguments of a call to one that it tests: those the ranges can't
     bound. *)
  let tested f args =
    match Hashtbl.find_opt counting f with
    | Some (n, is) when List.length args = n ->
        List.filter
          (fun i ->
            let (a : expr) = List.nth args i in
            a.typed = Type Types.int && not (Ranges.safe (range_of a)))
          is
    | _ -> []
  in
  (* A call inside one so called is left as it is: a copy of its caller would
     call its copy from two places. *)
  let called = Hashtbl.create 8 in
  let rec scan self (e : expr) =
    (match e.kind with
    | Call { func = { kind = Var f; _ }; args } when f <> self && tested f args <> [] ->
        Hashtbl.replace called f ()
    | _ -> ());
    List.iter (scan self) (Ast.children e)
  in
  List.iter
    (function
      | Def { name; value; _ }, _, _ -> scan name.name value
      | Expr e, _, _ -> scan "" e
      | _ -> ())
    entries;
  let copies = ref [] in
  let rec go self (e : expr) =
    match e.kind with
    | Call { func = { kind = Var f; _ } as func; args }
      when f <> self && (not (Hashtbl.mem called self)) && tested f args <> [] ->
        let is = tested f args in
        let last = List.fold_left max 0 is in
        (* Each argument up to the last tested is named first, in order. *)
        let named =
          List.mapi
            (fun i (a : expr) ->
              let a = go self a in
              match a.kind with
              | Var _ | Fn _ -> (None, a)
              | _ when i > last || (Rewrite.free a = [] && not (List.mem i is)) ->
                  (None, a)
              | _ ->
                  let x = Rewrite.made_name "a" in
                  (Some (Rewrite.binding_of a x, a), { a with kind = Var x }))
            args
        in
        let args = List.map snd named in
        let var i =
          let a = List.nth args i in
          match a.kind with Var n -> (n, a) | _ -> assert false
        in
        let copy = p "%s#loop%d" f (List.length !copies + 1) in
        copies := (copy, f) :: !copies;
        let call g = { e with kind = Call { func = { func with kind = Var g }; args } } in
        Rewrite.let_
          (List.filter_map fst named)
          {
            e with
            kind =
              If
                {
                  condition = within_tests e (List.map var is);
                  then_branch = call copy;
                  else_branch = Rewrite.renamed Fun.id [] (call f);
                };
            origin = None;
          }
    | _ -> Rewrite.map_children (go self) e
  in
  let each (top, outcome, shown) =
    match top with
    | Def ({ name; value; _ } as d) ->
        (Def { d with value = go name.name value }, outcome, shown)
    | Expr e -> (Expr (go "" e), outcome, shown)
    | _ -> (top, outcome, shown)
  in
  let entries = List.map each entries in
  if !copies = [] then None else Some (with_copies !copies entries, !copies)

(* Each form's type variables are numbered from zero by its own check: shifted
   apart, a number names one variable across the program, as the analyses of
   which variables are generic need. What a name's uses fixed is known by now. *)
let unique_vars entries =
  let offset = ref 0 in
  let rec walk f (e : expr) =
    f e;
    List.iter (walk f) (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      let exprs =
        match top with
        | Def { value; _ } -> [ value ]
        | Expr e -> [ e ]
        | On { handler; _ } -> [ handler ]
        | View { place; draw; _ } -> [ place; draw ]
        | _ -> []
      in
      let k = !offset and high = ref (-1) in
      let rec shift (t : Types.t) : Types.t =
        match t with
        | Var v ->
            high := max !high v;
            Var (v + k)
        | Con (c, ts) -> Con (c, List.map shift ts)
        | Fun (ps, r, a) -> Fun (List.map shift ps, shift r, shift a)
        | Record r -> Record (shift r)
        | Row_extend (l, t, r) -> Row_extend (l, shift t, shift r)
        | t -> Infer.resolved !Rewrite.env t
      in
      let num = function
        | Hidden v ->
            high := max !high v;
            Hidden (v + k)
        | Other t -> Other (shift t)
        | n -> n
      in
      let renumber (e : expr) =
        (match e.kind with
        | Match m when Rewrite.on_types m.clauses ->
            let clause ((q : pattern), b) =
              let takes = Option.map (fun (t, u) -> (shift t, shift u)) q.takes in
              ({ q with takes }, b)
            in
            e.kind <- Match { m with clauses = List.map clause m.clauses }
        | _ -> ());
        e.typed <-
          (match e.typed with
          | Type t -> Type (shift t)
          | Literal n -> Literal (num n)
          | Use (ns, t) -> Use (List.map num ns, shift t)
          | Generic (vs, t) ->
              List.iter (fun v -> high := max !high v) vs;
              Generic (List.map (( + ) k) vs, shift t)
          | t -> t)
      in
      List.iter (walk renumber) exprs;
      offset := k + !high + 1)
    entries

(* What the code in [fn] finds: the types it is told too. *)
let telling (fn : expr) env =
  match fn.typed with
  | Generic (vars, _) -> List.map (fun v -> (hidden v, (told v, RValue))) vars @ env
  | _ -> env

let generate ~show ?(window = false) ?(desktop = false) ?(names = [])
    ?(env = Infer.empty_env) ?(worked = fun _ -> None) entries =
  let entries = Rewrite.copies_in entries in
  Rewrite.env := env;
  unique_vars entries;
  (* A buffer is its vector, once the copy it may take is written in. *)
  let rec unbuffered (e : expr) =
    match e.kind with
    | Call { func = { kind = Var "buffer"; _ }; args = [ v ] } -> unbuffered v
    | _ -> Rewrite.map_children unbuffered e
  in
  let entries =
    let go = function
      | Def d -> Def { d with value = Rewrite.local_types (unbuffered d.value) }
      | Expr e -> Expr (Rewrite.local_types (unbuffered e))
      | t -> t
    in
    List.map (fun (top, outcome, shown) -> (go top, outcome, shown)) entries
  in
  let entries =
    let how = globals entries in
    Rewrite.written_in entries ~eligible:(fun n ->
        match Hashtbl.find_opt how n with Some (Direct _) -> true | _ -> false)
  in
  let how = globals entries in
  (* Before small functions are written out, which could carry a generic
     function's type variables outside it. *)
  let original = entries in
  (* Small functions are written out where they are called: each call's numbers
     have ranges of their own there. *)
  let entries =
    let small =
      Rewrite.small_functions entries ~eligible:(fun n ->
          Hashtbl.find_opt how n <> Some Cell)
    in
    let defined = Hashtbl.create 64 in
    List.iter
      (function Def d, _, _ -> Hashtbl.replace defined d.name.name () | _ -> ())
      entries;
    let written scope e =
      plainer ~own:(Hashtbl.mem defined)
        (Rewrite.locals_written (Rewrite.inline small [] scope e))
    in
    let go = function
      | Def ({ value = { kind = Fn l; _ } as v; _ } as d) ->
          let body = written (List.map (fun (b : binding) -> b.name) l.params) l.body in
          Def { d with value = { v with kind = Fn { l with body } } }
      | Def d -> Def { d with value = written [] d.value }
      | Expr e -> Expr (written [] e)
      | t -> t
    in
    List.map (fun (top, outcome, shown) -> (go top, outcome, shown)) entries
  in
  let needed = needed entries in
  let used n = Hashtbl.mem needed n in
  (* Whether a par/ part can run: a par/ function is used, or there is a par/let. *)
  let parts =
    let rec par_let (e : expr) =
      (match e.kind with Par_let _ -> true | _ -> false)
      || List.exists par_let (Ast.children e)
    in
    Hashtbl.fold
      (fun n () found -> found || String.starts_with ~prefix:"par/" n)
      needed false
    || List.exists
         (fun (top, _, _) ->
           match top with
           | Def { value = e; _ } | Expr e | On { handler = e; _ } -> par_let e
           | View { place; draw; _ } -> par_let place || par_let draw
           | _ -> false)
         entries
  in
  (* A function used above its definition, defined once and never changed, is
     reached through a typed reference, filled where it is defined. *)
  let forward = Hashtbl.create 8 in
  let changed = Rewrite.changed entries in
  let defined n =
    List.length
      (List.filter
         (fun (top, _, _) -> match top with Def d -> d.name.name = n | _ -> false)
         entries)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn _; typed; _ }; _ }
        when Hashtbl.find_opt how n = Some Cell
             && (match typed with Generic _ -> false | _ -> true)
             && (not (List.mem n changed))
             && defined n = 1 ->
          Hashtbl.replace forward n ()
      | _ -> ())
    entries;
  let is_cell n = Hashtbl.find_opt how n = Some Cell && not (Hashtbl.mem forward n) in
  let fresh = ref 0 in
  let name base =
    incr fresh;
    p "%s%d" base !fresh
  in
  let type_of (e : expr) =
    match e.typed with
    | Type t -> Some t
    | Literal (Known n) -> Some (Types.con (Num.name n))
    | _ -> None
  in
  let rec vars_of (t : Types.t) =
    match t with
    | Var v -> [ v ]
    | Con (_, ts) -> List.concat_map vars_of ts
    | Fun (ps, r, _) -> List.concat_map vars_of (r :: ps)
    | Record r -> vars_of r
    | Row_extend (_, t, r) -> vars_of t @ vars_of r
    | _ -> []
  in
  (* A function's parameter and result types: as checked, or for a generic
     function's copy, as its body uses them. *)
  let signature_types (fn : expr) (l : lambda) =
    match fn.typed with
    | Type (Fun (ps, r, _)) when List.length ps = List.length l.params ->
        (List.map Option.some ps, Some r)
    | _ ->
        ( List.map (fun (b : binding) -> Rewrite.find_var b.name l.body) l.params,
          type_of l.body )
  in
  (* The type variables a function a let names is generic in: each use gives
     them types of its own, so they appear nowhere outside the function. So does
     each use of one held in a map or a vector that a let names. A clause of a
     match on types is generic in those it is written with. Any other variable left
     at the end of a map's type stands for no keys, since nothing adds one to the
     keys a map was written with. *)
  let count table (e : expr) =
    let rec go (e : expr) =
      (match type_of e with
      | Some t ->
          List.iter
            (fun v ->
              Hashtbl.replace table v
                (1 + Option.value (Hashtbl.find_opt table v) ~default:0))
            (List.sort_uniq compare (vars_of t))
      | None -> ());
      List.iter go (Ast.children e)
    in
    go e
  in
  let everywhere = Hashtbl.create 256 and functions = ref [] in
  let generalized = Hashtbl.create 64 in
  let is_generalized v = Hashtbl.replace generalized v () in
  let rec held : Types.t -> unit = function
    | Fun _ as t -> List.iter is_generalized (vars_of t)
    | Con (_, ts) -> List.iter held ts
    | Record t -> held t
    | Row_extend (_, t, rest) ->
        held t;
        held rest
    | _ -> ()
  in
  let named (value : expr) =
    match value.kind with
    | Fn _ -> functions := value :: !functions
    | _ -> Option.iter held (type_of value)
  in
  let rec walk (e : expr) =
    (match e.kind with
    | Let { bindings; _ } -> List.iter (fun (_, value) -> named value) bindings
    | Match { clauses; _ } ->
        List.iter
          (fun ((q : pattern), _) ->
            let written (_, t) = List.iter is_generalized (vars_of t) in
            Option.iter written q.takes)
          clauses
    | _ -> ());
    List.iter walk (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      let each e =
        count everywhere e;
        walk e
      in
      match top with
      | Def { value; _ } ->
          named value;
          each value
      | Expr e | On { handler = e; _ } -> each e
      | View { place; draw; _ } ->
          each place;
          each draw
      | _ -> ())
    original;
  List.iter
    (fun (fn : expr) ->
      let l = match fn.kind with Fn l -> l | _ -> assert false in
      let inside = Hashtbl.create 64 in
      count inside fn;
      let ps, r = signature_types fn l in
      List.iter
        (fun v ->
          if Hashtbl.find_opt inside v = Hashtbl.find_opt everywhere v then
            is_generalized v)
        (List.concat_map vars_of (List.filter_map Fun.id (r :: ps))))
    !functions;
  let rec close (t : Types.t) : Types.t =
    match t with
    | Con (c, ts) -> Con (c, List.map close ts)
    | Fun (ps, r, a) -> Fun (List.map close ps, close r, a)
    | Record r -> Record (close r)
    | Row_extend (_, Con ("macro/Maybe", [ Var v ]), r)
      when not (Hashtbl.mem generalized v) ->
        close r
    | Row_extend (k, t, Var v) when not (Hashtbl.mem generalized v) ->
        Types.row_extend k (close t) Row_empty
    | Row_extend (k, t, r) -> Types.row_extend k (close t) (close r)
    | t -> t
  in
  (* A local function a let names and uses at one set of types is one
     function at those types: copied to them, it is typed. [kept] is told of
     each node made in another's place, so a copy's nodes keep their ranges. *)
  let rec local_copies ?(kept = fun _ _ -> ()) (e : expr) =
    let made e' =
      kept e e';
      e'
    in
    let e = made (Rewrite.map_children (local_copies ~kept) e) in
    match e.kind with
    | Let
        ({ bindings = [ (b, ({ kind = Fn _; typed = Type ft; _ } as fn)) ]; body; _ } as
         l)
      when Rewrite.has_var (close ft) -> (
        let rec uses (x : expr) =
          (match (x.kind, x.typed) with
            | Var n, Type t when n = b.name -> [ close t ]
            | _ -> [])
          @ List.concat_map uses (Ast.children x)
        in
        match List.sort_uniq compare (uses body) with
        | [ t ] when not (Rewrite.has_var t) ->
            let copy =
              Rewrite.renamed ~origin:kept
                (Rewrite.retyped (Rewrite.bind_types [] ft t))
                [] fn
            in
            let typed = match copy.typed with Type t -> close t | _ -> ft in
            if Rewrite.has_var typed then e
            else made { e with kind = Let { l with bindings = [ (b, copy) ] } }
        | _ -> e)
    | _ -> e
  in
  let entries =
    let go = function
      | Def ({ value = { kind = Fn l; _ } as v; _ } as d) ->
          Def
            { d with value = { v with kind = Fn { l with body = local_copies l.body } } }
      | Def d -> Def { d with value = local_copies d.value }
      | Expr e -> Expr (local_copies e)
      | t -> t
    in
    List.map (fun (top, outcome, shown) -> (go top, outcome, shown)) entries
  in
  let added = Ranges.added entries in
  (* What each number may be; a copy's nodes take their original's. *)
  let analyse entries =
    let assumed = Hashtbl.create 64 and keys = Hashtbl.create 32 in
    let lambdas = Ranges.Nodes.create 64 and fn_params = Hashtbl.create 8 in
    let outside = Hashtbl.create 16 in
    ( Ranges.analyse ~added ~assumed ~keys ~lambdas ~fn_params ~outside
        ~cell:(fun n -> Hashtbl.find_opt how n = Some Cell)
        ~plain:(fun n -> Hashtbl.find_opt how n = Some Plain)
        entries,
      assumed,
      keys,
      lambdas,
      fn_params,
      outside )
  in
  (* A pass that writes parts twice, then the ranges found again. *)
  let twice pass (entries, ((range_of, _, _, _, _, _) as found)) =
    let direct n =
      match Hashtbl.find_opt how n with Some (Direct _) -> true | _ -> false
    in
    match pass ~direct range_of entries with
    | Some (written, copies) ->
        (* A copy is used where its function is: one made at a call in code
           nothing uses would be printed, calling what isn't. *)
        List.iter
          (fun (copy, f) ->
            Hashtbl.replace how copy (Hashtbl.find how f);
            if Hashtbl.mem needed f then Hashtbl.replace needed copy ())
          copies;
        (written, analyse written)
    | None -> (entries, found)
  in
  let entries, (range_of, assumed, keys, lambdas, fn_params, outside) =
    twice within_loops (twice within_int (entries, analyse entries))
  in
  let origins = Ranges.Nodes.create 256 in
  let range e = range_of (Option.value (Ranges.Nodes.find_opt origins e) ~default:e) in
  let field_length, param_length =
    Ranges.lengths ~added ~range ~outside ~close
      ~plain:(fun n -> Hashtbl.find_opt how n = Some Plain)
      (List.filter (function Def { name; _ }, _, _ -> used name.name | _ -> true) entries)
  in
  (* The program's record types, numbered as they are met: their fields,
     sorted by key. *)
  let records = Hashtbl.create 8 and record_fields = Dynarray.create () in
  (* The types with constructors, at their arguments: each constructor's fields. *)
  let variants = Hashtbl.create 8 and variant_ctors = Dynarray.create () in
  let variant_types = Hashtbl.create 8 in
  let record_types = Hashtbl.create 16 in
  (* An Int every store keeps small is an int: a map's field, or what a
     constructor holds. *)
  let small ?row k r =
    let typed =
      Option.bind (Option.bind row (Ranges.key_of_type added k)) (Hashtbl.find_opt keys)
    in
    match (r, if typed = None then Hashtbl.find_opt keys k else typed) with
    | RInt, Some range when Ranges.safe range -> RSmall
    | RArray RInt, Some range when Ranges.safe range ->
        RArray (if range.lo >= 0. && range.hi <= 255. then RByte else RSmall)
    | _ -> r
  in
  let rec rep_of t = rep_closed (close t)
  and rep_closed (t : Types.t) =
    match t with
    | Con ("Bool", []) -> RBool
    | Con ("String", []) -> RStr
    | Con ("Unit", []) -> RUnit
    | Con (c, []) when Num.is_name c -> num_rep (Num.of_name c)
    | Con (("Vector" | "Buffer"), [ a ]) -> RArray (rep_closed a)
    | Record row when closed row -> (
        let fields =
          List.sort compare
            (List.map (fun (k, t) -> (k, small ~row k (rep_closed t))) (Types.fields row))
        in
        match Hashtbl.find_opt records fields with
        | Some i -> RRecord i
        | None ->
            let i = Dynarray.length record_fields in
            Dynarray.add_last record_fields fields;
            Hashtbl.add records fields i;
            Hashtbl.add record_types i t;
            RRecord i)
    | Fun (ps, r, _) -> RFn (List.map rep_closed ps, rep_closed r)
    (* As the natives give and take it: most of it is only parsed, then decoded. *)
    | Con ("vastra.json/Json", []) -> RValue
    | Con (key, args) when not (List.exists Rewrite.has_var args) -> (
        match Infer.Env.find_opt key env.types with
        | Some ({ Infer.ctors = _ :: _; shape = None; _ } as d) -> variant key args d
        | Some { Infer.shape = Some t; holds_itself = false; _ } ->
            rep_closed (close (Rewrite.given args t))
        | _ -> RValue)
    | _ -> RValue
  (* Numbered before its fields are found, so a type may hold itself. Keyed by what
     its arguments are in OCaml, as records are: an Option of a named record and an
     Option of the same fields written out are one type, not two converted through
     Value.t wherever they meet. An argument that is a Value.t keeps its type, as
     the fields it gives may differ. *)
  and variant key args (d : Infer.typedef) =
    let arg t = match rep_closed t with RValue -> Either.Left t | r -> Either.Right r in
    let k = (key, List.map arg args) in
    match Hashtbl.find_opt variants k with
    | Some i -> RVariant i
    | None ->
        let i = Dynarray.length variant_ctors in
        Dynarray.add_last variant_ctors [];
        Hashtbl.add variants k i;
        Hashtbl.add variant_types i (Types.Con (key, args));
        let fields c ts =
          List.mapi
            (fun k t ->
              small (Ranges.slot c k) (rep_closed (close (Rewrite.given args t))))
            ts
        in
        Dynarray.set variant_ctors i (List.map (fun (c, ts) -> (c, fields c ts)) d.ctors);
        RVariant i
  in
  let constructor i c = p "V%d_%s" i (mangle c) in
  let construct i c = function
    | [] -> constructor i c
    | xs -> p "(%s (%s))" (constructor i c) (String.concat ", " xs)
  in
  (* Whether OCaml's = on [r] is Vastra's: not where it could meet a record,
     which keeps the order it was written in, or a function. *)
  let rec plain ?(seen = []) = function
    | RFloat | RInt | RSmall | RByte | RBool | RStr | RUnit | RFixed _ -> true
    | RArray r -> plain ~seen r
    | RVariant i ->
        List.mem i seen
        || List.for_all
             (fun (_, fields) -> List.for_all (plain ~seen:(i :: seen)) fields)
             (Dynarray.get variant_ctors i)
    | _ -> false
  in
  (* An Option's: what its Some holds. *)
  let optional = function
    | RVariant i -> (
        match List.sort compare (Dynarray.get variant_ctors i) with
        | [ ("None", []); ("Some", [ r ]) ] -> Some (i, r)
        | _ -> None)
    | _ -> None
  in
  (* The type a rep stands for, where it stands for one: a generic function
     passed where a typed one is wanted is copied at it. *)
  let rec type_of_rep = function
    | RInt | RSmall | RByte -> Some Types.int
    | RFloat -> Some Types.float
    | RBool -> Some Types.bool
    | RStr -> Some Types.str
    | RUnit -> Some Types.unit
    | RFixed f -> Some (Types.con (Num.name (Fixed f)))
    | RArray r -> Option.map Types.vector (type_of_rep r)
    | RRecord i -> Hashtbl.find_opt record_types i
    | RVariant i -> Hashtbl.find_opt variant_types i
    | RFn (ps, r) -> (
        match (List.filter_map type_of_rep ps, type_of_rep r) with
        | ts, Some t when List.length ts = List.length ps ->
            Some (Types.Fun (ts, t, Types.plain))
        | _ -> None)
    | RValue -> None
  in
  (* An Int the ranges keep small, or a vector of them: an int, or an int array. *)
  let small_rep t r =
    if not (Ranges.safe r) then None
    else if t = Types.int then Some RSmall
    else
      match close t with
      | Con (("Vector" | "Buffer"), [ a ]) when a = Types.int ->
          Some (RArray (if r.lo >= 0. && r.hi <= 255. then RByte else RSmall))
      | _ -> None
  in
  let small t node = small_rep t (range node) <> None in
  (* A parameter that is a function, typed as the functions passed to it take
     and give their numbers. *)
  let fn_rep t (rs, r) =
    match close t with
    | Fun (ps, res, _) when List.length ps = List.length rs ->
        let one t r = Option.value (small_rep t r) ~default:(rep_of t) in
        RFn (List.map2 one ps rs, one res r)
    | _ -> rep_of t
  in
  let rep_e e =
    match type_of e with
    | Some t when small t e -> Option.get (small_rep t (range e))
    | t -> Option.fold t ~none:RValue ~some:rep_of
  in
  let rec ocaml_type = function
    | RValue -> "Value.t"
    | RInt -> "Z.t"
    | RSmall -> "int"
    | RFloat -> "float"
    | RBool -> "bool"
    | RStr -> "string"
    | RUnit -> "unit"
    | RFixed _ -> "int"
    | RArray RByte -> "Bytes.t"
    | RArray r -> p "(%s array)" (ocaml_type r)
    | RByte -> "int"
    | RRecord i -> p "r%d" i
    | RVariant i -> p "v%d" i
    | RFn ([], r) -> p "(unit -> %s)" (ocaml_type r)
    | RFn (ps, r) -> p "(%s)" (String.concat " -> " (List.map ocaml_type (ps @ [ r ])))
  in
  (* A vector of Ints that each fit a byte is OCaml's Bytes, as a hand-written
     program holds such counts: an eighth of the room, and nothing for the
     collector to look through. Its element [r] reads and writes as an int. *)
  let elem r = if r = RByte then RSmall else r in
  let get_at r a j =
    if r = RByte then p "(Char.code (Bytes.unsafe_get %s %s))" a j
    else p "(Array.unsafe_get %s %s)" a j
  in
  let set_at r a j v =
    if r = RByte then p "Bytes.unsafe_set %s %s (Char.unsafe_chr %s)" a j v
    else p "Array.unsafe_set %s %s %s" a j v
  in
  (* The lengths a loop works out once, of the vectors it passes on as they are,
     by the code of each and of a name given it to read. *)
  let lengths = Hashtbl.create 16 in
  let length_of r a =
    match Hashtbl.find_opt lengths a with
    | Some n -> n
    | None -> p "%s.length %s" (if r = RByte then "Bytes" else "Array") a
  in
  (* A fresh name for vector [c], to read it by, with its length if known. *)
  let vector c =
    let a = name "a" in
    Option.iter (Hashtbl.replace lengths a) (Hashtbl.find_opt lengths c);
    a
  in
  let copied r a = p "(%s.copy %s)" (if r = RByte then "Bytes" else "Array") a in
  (* While [f] prints, the code of each parameter of function [fname] has the
     length every call gives it, where it has one and no name inside hides it. *)
  let given_length fname (l : lambda) j =
    match param_length fname j with
    | Some n when not (Rewrite.rebinds (List.nth l.params j).name l.body) -> Some n
    | _ -> None
  in
  let given_lengths fname (l : lambda) codes f =
    let was = List.map (fun c -> (c, Hashtbl.find_opt lengths c)) codes in
    List.iteri
      (fun j c ->
        match given_length fname l j with
        | Some n -> Hashtbl.replace lengths c (string_of_int n)
        | None -> Hashtbl.remove lengths c)
      codes;
    let x = f () in
    List.iter
      (fun (c, w) ->
        match w with
        | Some n -> Hashtbl.replace lengths c n
        | None -> Hashtbl.remove lengths c)
      was;
    x
  in
  (* Whether [index] is inside vector [a], of a length known when printing. *)
  let known_inside a (index : expr) =
    match Option.bind (Hashtbl.find_opt lengths a) int_of_string_opt with
    | Some k ->
        let r = range index in
        (not r.nan) && r.lo >= 0. && r.hi <= float_of_int (k - 1)
    | None -> false
  in
  let field i k = p "r%d_%s" i (mangle k) in
  let field_rep i k = List.assoc k (Dynarray.get record_fields i) in
  (* The length of field k of every record of type i, where all have one. *)
  let long i k =
    match Hashtbl.find_opt record_types i with
    | Some (Types.Record row) -> Option.bind (Ranges.key_of_type added k row) field_length
    | _ -> None
  in
  (* A record's order is a float when its fields are, so it stays flat. *)
  let all_floats i =
    List.for_all (fun (_, r) -> r = RFloat) (Dynarray.get record_fields i)
  in
  let orders = Hashtbl.create 8 in
  let order i keys =
    let o =
      match Hashtbl.find_opt orders keys with
      | Some o -> o
      | None ->
          let o = p "o%d" (Hashtbl.length orders + 1) in
          Hashtbl.add orders keys o;
          o
    in
    if all_floats i then o ^ "f" else o
  in
  (* A record with Floats beside other fields keeps two or more of them in a
     record of their own, r'f, which OCaml lays flat: it would box each. *)
  let apart i k =
    let fs = Dynarray.get record_fields i in
    field_rep i k = RFloat
    && (not (all_floats i))
    && List.length (List.filter (fun (_, r) -> r = RFloat) fs) >= 2
  in
  (* A record a loop keeps as a variable for each field, by the code that
     stands for it: reading a field reads its variable. *)
  let scalars = Hashtbl.create 8 in
  let read i k c =
    let code =
      match Hashtbl.find_opt scalars c with
      | Some vars -> List.assoc k vars
      | None when apart i k -> p "(%s).r%d'f.%s" c i (field i k)
      | None -> p "(%s).%s" c (field i k)
    in
    Option.iter (fun n -> Hashtbl.replace lengths code (string_of_int n)) (long i k);
    code
  in
  let fields_of i fields =
    let set (k, c) = p "%s = %s" (field i k) c in
    let near, far = List.partition (fun (k, _) -> not (apart i k)) fields in
    (List.map set near, List.map set far)
  in
  (* A record [i] of order [o], from each field's code. *)
  let built i o fields =
    let near, far = fields_of i fields in
    let far =
      if far = [] then [] else [ p "r%d'f = { %s }" i (String.concat "; " far) ]
    in
    p "{ r%d' = %s; %s }" i o (String.concat "; " (near @ far))
  in
  (* A record kept as a variable for its order and one for each field. *)
  let itself (ri, o, vars) =
    built ri ("!" ^ o) (List.map (fun (k, x) -> (k, "!" ^ x)) vars)
  in
  (* [x], a record [i], with new code for some fields, or none, a copy. Its
     Floats' record is copied too, as a write in place may change it. *)
  let with_fields i x fields =
    let near, far = fields_of i fields in
    let far =
      let floats = List.filter (fun (k, _) -> apart i k) (Dynarray.get record_fields i) in
      match (far, floats) with
      | [], [] -> []
      | [], (k, _) :: _ ->
          let f = field i k in
          [ p "r%d'f = { %s.r%d'f with %s = %s.r%d'f.%s }" i x i f x i f ]
      | far, _ -> [ p "r%d'f = { %s.r%d'f with %s }" i x i (String.concat "; " far) ]
    in
    let near = if near @ far = [] then [ p "r%d' = %s.r%d'" i x i ] else near in
    p "{ %s with %s }" x (String.concat "; " (near @ far))
  in
  (* Field [k] of record [x], of type [i], given [v] in place. *)
  let set_field i k x v =
    if apart i k then p "%s.r%d'f.%s <- %s" x i (field i k) v
    else p "%s.%s <- %s" x (field i k) v
  in
  let rec box r code =
    match r with
    | RValue -> code
    | RInt -> p "(Value.Int %s)" code
    | RSmall -> p "(Value.Int (Z.of_int %s))" code
    | RFloat -> p "(Value.Float %s)" code
    | RBool -> p "(Value.Bool %s)" code
    | RStr -> p "(Value.Str %s)" code
    | RUnit -> p "(let () = %s in Value.Unit)" code
    | RFixed f -> p "(Rt.fixed_value Num.%s %s)" (Num.name (Fixed f)) code
    | RArray RValue -> p "(Value.Vector %s)" code
    | RArray RByte -> box (RArray RSmall) (p "(ints_of %s)" code)
    | RArray r ->
        let x = name "x" in
        p "(Value.Vector (Array.map (fun %s -> %s) %s))" x (box r x) code
    | RByte -> box RSmall code
    | RRecord i -> p "(box_r%d %s)" i code
    | RVariant i -> p "(box_v%d %s)" i code
    | RFn (ps, r) ->
        let f = name "f" and xs = List.map (fun _ -> name "x") ps in
        p
          "(let %s = %s in Value.Builtin { builtin_name = \"\"; run = (function [ %s ] \
           -> %s | _ -> Rt.internal \"wrong number of arguments\") })"
          f code (String.concat "; " xs)
          (box r (call f (List.map2 unbox ps xs)))
  and unbox r code =
    match r with
    | RValue -> code
    | RInt -> p "(Rt.int %s)" code
    | RSmall -> p "(Z.to_int (Rt.int %s))" code
    | RFloat -> p "(Rt.float %s)" code
    | RBool -> p "(Rt.truth %s)" code
    | RStr -> p "(Rt.str %s)" code
    | RUnit -> p "(ignore %s)" code
    | RFixed f -> p "(Rt.fixed Num.%s %s)" (Num.name (Fixed f)) code
    | RArray RValue -> p "(Rt.items %s)" code
    | RArray RByte -> p "(bytes_of %s)" (unbox (RArray RSmall) code)
    | RArray r ->
        let x = name "x" in
        p "(Array.map (fun %s -> %s) (Rt.items %s))" x (unbox r x) code
    | RByte -> unbox RSmall code
    | RRecord i -> p "(unbox_r%d %s)" i code
    | RVariant i -> p "(unbox_v%d %s)" i code
    | RFn (ps, r) ->
        let f = name "f" and xs = List.map (fun _ -> name "x") ps in
        p "(let %s = %s in fun %s -> %s)" f code (params xs)
          (unbox r
             (p "(Rt.apply %s [ %s ])" f (String.concat "; " (List.map2 box ps xs))))
  in
  let rec coerce have want code =
    if have = want then code
    else
      match (have, want) with
      | RValue, r -> unbox r code
      | r, RValue -> box r code
      | RSmall, RInt -> p "(Z.of_int %s)" code
      | RInt, RSmall -> p "(Z.to_int %s)" code
      | RByte, r -> coerce RSmall r code
      | r, RByte -> coerce r RSmall code
      | RArray RByte, RArray c ->
          coerce (RArray RSmall) (RArray c) (p "(ints_of %s)" code)
      | RArray a, RArray RByte ->
          p "(bytes_of %s)" (coerce (RArray a) (RArray RSmall) code)
      | RFn (ps, r), RFn (qs, s) when List.length ps = List.length qs ->
          let f = name "f" and xs = List.map (fun _ -> name "x") qs in
          let args = List.map2 (fun (q, p') x -> coerce q p' x) (List.combine qs ps) xs in
          p "(let %s = %s in fun %s -> %s)" f code (params xs) (coerce r s (call f args))
      | RArray a, RArray c ->
          let x = name "x" in
          p "(Array.map (fun %s -> %s) %s)" x (coerce a c x) code
      | _ -> unbox want (box have code)
  in
  (* Values defined once as a literal, or as the name of one: a use prints the
     literal. *)
  let literals = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def
          { name; value = { kind = Int _ | Hex _ | Float _ | Bool _ | Str _; _ } as v; _ }
        when Hashtbl.find_opt how name.name = Some Plain ->
          Hashtbl.replace literals name.name v
      | Def { name; value = { kind = Var m; _ }; _ }
        when Hashtbl.find_opt how name.name = Some Plain && Hashtbl.mem literals m ->
          Hashtbl.replace literals name.name (Hashtbl.find literals m)
      (* or as an Int the ranges know to be one number, as (div size grid) *)
      | Def { name; value; _ }
        when Hashtbl.find_opt how name.name = Some Plain
             && type_of value = Some Types.int
             && (range value).lo = (range value).hi
             && Ranges.safe (range value) ->
          let k = Z.of_float (range value).lo in
          let lit = { value with kind = Int k; typed = Literal (Known Num.Int) } in
          Ranges.Nodes.replace origins lit value;
          Hashtbl.replace literals name.name lit
      | _ -> ())
    entries;
  (* A constant vector whose length its definition fixes, written out or made
     by map over a range of whole numbers written: reads at an index the ranges
     keep inside it go unchecked, wherever a function reads it, since the
     checker lets no function run before a constant it reads is defined. *)
  let rec count (e : expr) =
    let int k = if Z.fits_int k then Some (Z.to_int k) else None in
    let whole (b : expr) =
      match b.kind with
      | Int k | Hex k -> int k
      | Var m -> (
          match Hashtbl.find_opt literals m with
          | Some { kind = Int k | Hex k; _ } -> int k
          | _ -> None)
      | _ -> None
    in
    match e.kind with
    | Vector es -> Some (List.length es)
    | Call { func = { kind = Var ("map" | "map-indexed"); _ }; args = [ _; v ] } ->
        count v
    | Call { func = { kind = Var "range"; _ }; args = [ b ] } -> whole b
    | Call { func = { kind = Var "range"; _ }; args = [ a; b ] } -> (
        match (whole a, whole b) with
        | Some a, Some b -> Some (max 0 (b - a))
        | _ -> None)
    | _ -> None
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value; _ } when Hashtbl.find_opt how name.name = Some Plain ->
          let known k c =
            Hashtbl.replace lengths (c ^ mangle name.name) (string_of_int k)
          in
          Option.iter (fun k -> List.iter (known k) [ "g_"; "!g_" ]) (count value)
      | _ -> ())
    entries;
  let natives = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Native { name; ocaml = None; _ } -> Hashtbl.replace natives name.name ()
      | _ -> ())
    entries;
  (* What a cell holds, as its definitions give it: a function stays a Value.t,
     so a definition that replaces it is called. *)
  let cell_reps = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value; _ }
        when is_cell name.name && not (Hashtbl.mem cell_reps name.name) ->
          (* Its type, not its first value's range: set! and update! change it. *)
          Hashtbl.replace cell_reps name.name
            (match value.kind with
            | Fn _ | Run _ -> RValue
            | _ -> Option.fold (type_of value) ~none:RValue ~some:rep_of)
      | _ -> ())
    entries;
  let cell_rep n = Option.value (Hashtbl.find_opt cell_reps n) ~default:RValue in
  (* Each global as typed code reaches it, once defined: its OCaml name and
     rep. A typed function's Value.t, named for printing, is in [values]. *)
  let reps = Hashtbl.create 64 and values = Hashtbl.create 64 in
  (* A built-in that no definition uses isn't defined, though generic code
     may still call it as a value, through Rt.apply: it is found where it is
     called. *)
  let global n =
    if is_cell n then (p "!g_%s" (mangle n), cell_rep n)
    else
      match Hashtbl.find_opt reps n with
      | Some found -> found
      | None when List.mem_assoc n Builtins.all ->
          (p "(List.assoc %S (Builtins.all @ !Builtins.extra))" n, RValue)
      | None -> (p "g_%s" (mangle n), RValue)
  in
  let asks_types = ref false in
  let num env = function
    | Known (Fixed _ as t) -> p "(Ast.Known (Num.Fixed Num.%s))" (Num.name t)
    | Known t -> p "(Ast.Known Num.%s)" (Num.name t)
    | Hidden v -> told v
    | Other t -> p "(Ast.told_with [] (Ast.Other %s))" (type_code env t)
  in
  (* The types a generic name is used at, for a generic function's original,
     which is told them as it runs. *)
  let types env (e : expr) =
    match e.typed with Use (ns, _) -> List.map (num env) ns | _ -> []
  in
  let at env (e : expr) code =
    match e.typed with
    | In_module m -> p "(Value.in_module %S %s)" m code
    | Use _ -> p "(Value.at %s [ %s ])" code (String.concat "; " (types env e))
    | _ -> code
  in
  let signature ?name fn (l : lambda) =
    let ps, r = signature_types fn l in
    (* A named function's parameters take its calls' ranges; one written in
       place, what the call that is given it gives it. *)
    let calls =
      match name with
      | Some n -> Hashtbl.find_opt assumed n
      | None ->
          Ranges.Nodes.find_opt lambdas
            (Option.value (Ranges.Nodes.find_opt origins fn) ~default:fn)
    in
    let param i t =
      match (t, calls) with
      | Some t, Some rs when small_rep t (List.nth rs i) <> None ->
          Option.get (small_rep t (List.nth rs i))
      | Some t, _ when Option.is_some name && Hashtbl.mem fn_params (Option.get name, i)
        ->
          fn_rep t (Hashtbl.find fn_params (Option.get name, i))
      | t, _ -> Option.fold t ~none:RValue ~some:rep_of
    in
    let result =
      match r with
      | Some t when small t l.body -> Option.get (small_rep t (range l.body))
      | t -> Option.fold t ~none:RValue ~some:rep_of
    in
    (List.mapi param ps, result)
  in
  let open_ = function Some t -> Rewrite.has_var (close t) | None -> false in
  (* A function value's types, where none is left open. *)
  let fn_signature (fn : expr) l =
    match fn.typed with
    | Generic _ -> None
    | _ ->
        let ps, r = signature_types fn l in
        if r = None || List.exists open_ (r :: ps) then None else Some (signature fn l)
  in
  (* Functions defined once that are generic, over numbers or other types: each
     use whose types fix them all gets a copy at those types, typed throughout. *)
  let generics = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn _; typed; _ } as fn; _ }
        when not (is_cell name.name) -> (
          match typed with
          | Generic _ -> Hashtbl.replace generics name.name fn
          | Type t when Rewrite.has_var t -> Hashtbl.replace generics name.name fn
          | _ -> ())
      | _ -> ())
    entries;
  let copies = Hashtbl.create 16 and wanted = Queue.create () in
  (* Each copy's lambda, by its name. *)
  let copy_lambdas = Hashtbl.create 16 in
  let rec tails (t : Types.t) =
    match t with
    | Row_extend (_, t, Var v) -> v :: tails t
    | Con (_, ts) -> List.concat_map tails ts
    | Fun (ps, r, _) -> List.concat_map tails (r :: ps)
    | Record r -> tails r
    | Row_extend (_, t, r) -> tails t @ tails r
    | _ -> []
  in
  (* The generic function whose original is being written: its calls to itself
     call it, since its copies come after it. *)
  let writing = ref "" in
  let copy_of (use : expr) n args =
    match Hashtbl.find_opt generics n with
    | None -> None
    | Some _ when n = !writing -> None
    | Some fn -> (
        let l = match fn.kind with Fn l -> l | _ -> assert false in
        let ps, r = signature_types fn l in
        let bind acc p t =
          match (p, t) with
          | Some p, Some t -> Rewrite.bind_types acc p (close t)
          | _ -> acc
        in
        let numbers =
          match (use.typed, fn.typed) with
          | Use (ns, _), Generic (vars, _) when List.length ns = List.length vars ->
              List.combine vars
                (List.map type_told ns)
          | _ -> []
        in
        let subst =
          match use.typed with
          | (Type (Fun (ups, ur, _)) | Use (_, Fun (ups, ur, _)))
            when List.length ups = List.length ps ->
              List.fold_left2 bind (bind numbers r (Some ur)) ps
                (List.map Option.some ups)
          | _ -> numbers
        in
        let subst =
          match args with
          | Some args when List.length args = List.length ps ->
              List.fold_left2 bind subst ps (List.map type_of args)
          | _ -> subst
        in
        (* A row only the result has, and nothing fixes, is the keys the
           function writes; any other variable must be fixed, since a
           parameter's open row may hold keys the copy can't see. *)
        let types = List.filter_map Fun.id (r :: ps) in
        let in_params = List.concat_map vars_of (List.filter_map Fun.id ps) in
        let rows =
          List.filter
            (fun v -> not (List.mem v in_params))
            (Option.fold r ~none:[] ~some:tails)
        in
        let subst =
          subst
          @ List.filter_map
              (fun v ->
                if List.mem_assoc v subst then None else Some (v, Types.Row_empty))
              (List.sort_uniq compare rows)
        in
        (* So is any other variable only the result has, as an empty vector's
           elements: the function can make no value of it, so the copy takes
           it as Unit. *)
        let only_result =
          List.filter
            (fun v -> not (List.mem v in_params))
            (Option.fold r ~none:[] ~some:vars_of)
        in
        let subst =
          subst
          @ List.filter_map
              (fun v ->
                if List.mem_assoc v subst then None else Some (v, Types.con "Unit"))
              (List.sort_uniq compare only_result)
        in
        let fixed v =
          match List.assoc_opt v subst with
          | Some t -> not (Rewrite.has_var t)
          | None -> false
        in
        if not (List.for_all fixed (List.concat_map vars_of types)) then None
        else
          let key = (n, List.sort compare subst) in
          match Hashtbl.find_opt copies key with
          | Some c -> c
          | None ->
              let origin o c = Ranges.Nodes.replace origins c o in
              let copy = Rewrite.renamed ~origin (Rewrite.retyped subst) [] fn in
              (* At its types, its local functions may be typed too. *)
              let copy =
                match copy.kind with
                | Fn cl ->
                    let kept o c =
                      origin (Option.value (Ranges.Nodes.find_opt origins o) ~default:o) c
                    in
                    { copy with kind = Fn { cl with body = local_copies ~kept cl.body } }
                | _ -> copy
              in
              let c =
                match copy.kind with
                | Fn cl ->
                    let ps, r = signature_types copy cl in
                    if List.exists open_ (r :: ps) || r = None then None
                    else
                      let i = Hashtbl.length copies + 1 in
                      let sig_ = signature ~name:n copy cl in
                      Queue.add (n, i, cl, sig_) wanted;
                      Hashtbl.replace copy_lambdas (p "f%d_%s" i (mangle n)) cl;
                      Some
                        ( p "f%d_%s" i (mangle n),
                          p "g%d_%s" i (mangle n),
                          RFn (fst sig_, snd sig_) )
                | _ -> None
              in
              Hashtbl.add copies key c;
              c)
  in
  (* Code that may write in place what other code reads: a set or an update
     not copied at each step of its path, or a call that may write what it is
     given, to a function of the program's or to a native given one. *)
  let rec writes (e : expr) =
    let in_place path =
      match !(e.copies) with
      | None -> false
      | Some cs ->
          let levels = List.init (List.length path) Fun.id in
          List.exists (fun l -> not (List.mem (Level l) cs)) levels
    in
    let given (a : expr) =
      match (a.kind, a.typed) with
      | Fn l, _ -> writes l.body
      | Var f, _ when Hashtbl.mem natives f -> false
      | _, Type (Fun _) -> true
      | _ -> writes a
    in
    match e.kind with
    | Fn _ -> false
    | (Set { path; _ } | Update { path; _ }) when in_place path -> true
    | Call { func = { kind = Var f; _ }; args } when Hashtbl.mem natives f ->
        List.exists given args
    | Call _ -> true
    | _ -> List.exists writes (Ast.children e)
  in
  (* Storage a call keeps for its next (Rt.take). A function that acts on
     nothing, takes no function, calls itself nowhere and no function of the
     program last holds its lets' values only until it returns, unless what it
     gives back may hold them: no cell or task outlives it otherwise. A
     let there whose value has a vector a loop makes is [kept]; what makes that
     value, the records, vectors and loops at its ends through lets, branches and
     the program's functions, is [made]; and its next call makes them again in
     what they were made in. *)
  let bodies = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn l; _ }; _ } -> Hashtbl.replace bodies name.name l
      | _ -> ())
    entries;
  let rec ends into seen scope (e : expr) =
    let go = ends into seen scope and mark () = Ranges.Nodes.replace into e () in
    match e.kind with
    | Record fields -> mark (); List.iter (fun (_, v) -> go v) fields
    | Vector items -> mark (); List.iter go items
    | Call { func = { kind = Var ("map" | "map-indexed"); _ }; args = [ f; _ ] } -> (
        mark ();
        match f.kind with Fn l -> go l.body | _ -> ())
    | Let { bindings; body; _ } ->
        let named = List.map (fun ((b : binding), v) -> (b.name, v)) bindings in
        ends into seen (named @ scope) body
    | If { then_branch; else_branch; _ } -> go then_branch; go else_branch
    | Match { clauses; _ } -> List.iter (fun (_, b) -> go b) clauses
    | (Var f | Call { func = { kind = Var f; _ }; _ }) when not (List.mem f seen) -> (
        let ends = ends into (f :: seen) in
        match (e.kind, List.assoc_opt f scope, Hashtbl.find_opt bodies f) with
        | Var _, Some v, _ -> ends scope v
        | Call _, Some { kind = Fn l; _ }, _ -> ends scope l.body
        | Call _, None, Some l -> ends [] l.body
        | _ -> ())
    | _ -> ()
  in
  (* Every rep a value held as [r] may hold, [r] too. *)
  let rec held seen r =
    if List.mem r seen then seen
    else
      let all = List.fold_left held (r :: seen) in
      match r with
      | RArray h -> all [ h ]
      | RRecord i -> all (List.map snd (Dynarray.get record_fields i))
      | RVariant i -> all (List.concat_map snd (Dynarray.get variant_ctors i))
      | _ -> r :: seen
  in
  (* Whether calling [f] may call [n] again. *)
  let reaches f n =
    let seen = Hashtbl.create 16 in
    let rec go f =
      f = n
      || (not (Hashtbl.mem seen f))
         && (Hashtbl.replace seen f ();
             match Hashtbl.find_opt bodies f with
             | Some (l : lambda) -> List.exists go (Ast.references l.body)
             | None -> false)
    in
    go f
  in
  (* Whether [n]'s body calls last a function that may call [n] again: marking
     the body would make that call no longer the last, and such a loop needs it
     to be. *)
  let rec calls_last n bound (e : expr) =
    match e.kind with
    | Let { bindings; body; _ } ->
        calls_last n (List.map (fun ((b : binding), _) -> b.name) bindings @ bound) body
    | If { then_branch; else_branch; _ } ->
        calls_last n bound then_branch || calls_last n bound else_branch
    | Match { clauses; _ } ->
        List.exists (fun (q, b) -> calls_last n (Ast.names q @ bound) b) clauses
    | Call { func = { kind = Var f; _ }; _ } ->
        List.mem f bound || ((not (Hashtbl.mem natives f)) && reaches f n)
    | Call _ -> true
    | _ -> false
  in
  let rec lets (e : expr) =
    let inside = List.concat_map lets (Ast.children e) in
    match e.kind with
    | Fn _ | Par_let _ -> []
    | Let { bindings; how = Names; _ } -> List.map snd bindings @ inside
    | _ -> inside
  in
  (* A function given one may act through it, whatever its own type says. *)
  let rec takes_fn : Types.t -> bool = function
    | Fun _ -> true
    | Con (_, ts) -> List.exists takes_fn ts
    | Record r -> takes_fn r
    | Row_extend (_, t, r) -> takes_fn t || takes_fn r
    | _ -> false
  in
  (* In a loop's turn, a vector a loop makes for a let that only lends it to the
     program's functions, plain, whose results can't hold it, or reads it by
     index, is done with at the turn's end: the call keeps one array for its
     turns to make it in. *)
  let lendable (func : expr) (call : expr) r =
    match func.typed with
    | Type (Fun (ps, _, (Con ("plain", []) | Var _ | Gen _)))
      when not (List.exists takes_fn ps) ->
        not
          (List.exists
             (fun h -> h = r || match h with RValue | RFn _ -> true | _ -> false)
             (held [] (rep_e call)))
    | _ -> false
  in
  let rec lent self x r (e : expr) =
    match e.kind with
    | Var n -> n <> x
    | Read { target = { kind = Var n; _ }; path } when n = x ->
        List.for_all (function At i -> lent self x r i | Key _ -> true) path
    | Call { func = { kind = Var f; _ } as func; args }
      when f <> self && Hashtbl.mem bodies f ->
        let given (a : expr) = match a.kind with Var n -> n = x | _ -> false in
        ((not (List.exists given args)) || lendable func e r)
        && List.for_all (fun a -> given a || lent self x r a) args
    | Fn _ -> not (Rewrite.mentions x e)
    | _ -> List.for_all (lent self x r) (Ast.children e)
  in
  let rec turns self (e : expr) =
    match e.kind with
    | Fn _ | Par_let _ -> []
    | Let { bindings = [ (b, v) ]; body; how = Names } -> (
        let rest = turns self body in
        match (v.kind, rep_e v) with
        | Call { func = { kind = Var ("map" | "map-indexed"); _ }; _ }, (RArray _ as r)
          when lent self b.name r body ->
            v :: rest
        | _ -> turns self v @ rest)
    | _ -> List.concat_map (turns self) (Ast.children e)
  in
  let lending = Ranges.Nodes.create 8 in
  let makes_vector v =
    let found = Ranges.Nodes.create 8 in
    ends found [] [] v;
    Ranges.Nodes.fold
      (fun (e : expr) () k -> k || match e.kind with Call _ -> true | _ -> false)
      found false
  in
  let kept = Ranges.Nodes.create 8 and made = Ranges.Nodes.create 32 in
  let regions = Hashtbl.create 8 and outlive = ref [] in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; typed = Type t; _ } as f; _ }
        when (match close t with
             (* An effect nothing fixed is plain: a call that acts would. *)
             | Fun (ps, _, (Con ("plain", []) | Var _ | Gen _)) ->
                 not (List.exists takes_fn ps)
             | _ -> false)
             && (not (Rewrite.has_var t))
             && (not (List.mem n (Ast.references l.body)))
             && not (calls_last n [] l.body) ->
          let result = snd (signature ~name:n f l) in
          let given = held [] result in
          let values = List.filter makes_vector (lets l.body) in
          let any = List.exists (function RValue | RFn _ -> true | _ -> false) given in
          (* What it gives back may hold what it made only where the copy list
             finds a value it made, or one held elsewhere: the rest are parts
             of what it was given. *)
          let rec under r = function
            | [] -> Some r
            | k :: keys -> (
                match r with
                | RRecord i ->
                    Option.bind
                      (List.assoc_opt k (Dynarray.get record_fields i))
                      (fun r -> under r keys)
                | _ -> None)
          in
          let outlasts =
            match worked n with
            | Some (Copies.Worked s)
              when let l = s.result in
                   (not l.made)
                   && l.outer = None && l.inside = None
                   && List.compare_lengths (Copies.params_in l.gives) l.gives = 0 ->
                List.concat_map
                  (fun (keys, part) ->
                    match (part, under result keys) with
                    | Copies.Of (Param _, _), _ -> []
                    | _, Some r -> held [] r
                    | _, None -> given)
                  s.result.parts
            | _ -> given
          in
          if values <> [] && not any then (
            Hashtbl.replace regions n ();
            outlive := outlasts @ !outlive;
            List.iter (fun v -> Ranges.Nodes.replace kept v (); ends made [] [] v) values)
      | _ -> ())
    entries;
  (* The repeats a window's view reaches, through the program's functions,
     which take what they made the frame before while it draws (Rt.draw). *)
  let drawn = Ranges.Nodes.create 8 and draws = ref 0 in
  let rec reach seen (e : expr) =
    (match e.kind with
    | Call { func = { kind = Var "repeat"; _ }; _ } -> Ranges.Nodes.replace drawn e ()
    | Call { func = { kind = Var f; _ }; _ } when not (List.mem f !seen) -> (
        seen := f :: !seen;
        match Hashtbl.find_opt bodies f with Some l -> reach seen l.body | None -> ())
    | _ -> ());
    List.iter (reach seen) (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | View { draw; _ } -> (
          match rep_e draw with
          | RFn ([], RArray (RFixed _)) -> reach (ref []) draw
          | _ -> ())
      | _ -> ())
    entries;
  (* A function whose every end is a record made again in place takes, as it
     starts, the one it made the last time, and its end writes the new one
     there: one Rt.take a call. What a key of that record holds, if it is only
     ever one vector or record made again in place, or an empty vector, is made
     again in what the key held: that value alone made what the key holds, and
     is made once a call. *)
  let roots = Hashtbl.create 8 and ending = Ranges.Nodes.create 8 in
  let over = Ranges.Nodes.create 8 in
  let rec tails scope (e : expr) =
    match e.kind with
    | Let { bindings; body; _ } ->
        let bind s ((b : binding), v) = (b.name, v) :: s in
        tails (List.fold_left bind scope bindings) body
    | If { then_branch; else_branch; _ } ->
        tails scope then_branch @ tails scope else_branch
    | Match { clauses; _ } ->
        let hide q = List.filter (fun (x, _) -> not (List.mem x (Ast.names q))) in
        List.concat_map (fun (q, b) -> tails (hide q scope) b) clauses
    | _ -> [ (e, scope) ]
  in
  (* The values made in place [e] may give, and None for any other. A let's
     value sees the names before it. *)
  let rec gives scope e =
    let rec named x = function
      | [] -> None
      | (y, v) :: rest -> if x = y then Some (v, rest) else named x rest
    in
    List.concat_map
      (fun ((e : expr), scope) ->
        match (e.kind, match e.kind with Var x -> named x scope | _ -> None) with
        | _, Some (v, before) -> gives before v
        | Vector [], _ -> []
        | _ when Ranges.Nodes.mem made e -> [ Some e ]
        | _ -> [ None ])
      (tails scope e)
  in
  Hashtbl.iter
    (fun n (l : lambda) ->
      let ends = tails [] l.body in
      let records =
        List.filter_map
          (fun ((e : expr), s) ->
            match e.kind with
            | Record fs when Ranges.Nodes.mem made e -> Some (e, fs, s)
            | _ -> None)
          ends
      in
      let keys (_, fs, _) = List.map fst fs in
      match records with
      | first :: _
        when List.length records = List.length ends
             && List.for_all (fun r -> keys r = keys first) records
             && not (List.mem n (Ast.references l.body)) ->
          Hashtbl.replace roots n (keys first);
          List.iter (fun (e, _, _) -> Ranges.Nodes.replace ending e n) records;
          let at k =
            List.concat_map (fun (_, fs, s) -> gives s (List.assoc k fs)) records
          in
          List.iter
            (fun k ->
              match at k with
              | Some v :: rest
                when List.for_all (function Some u -> u == v | None -> false) rest ->
                  Ranges.Nodes.replace over v (n, k)
              | _ -> ())
            (keys first)
      | _ -> ())
    bodies;
  (* While a root's body is written: its name, its record, and the old one. *)
  let root = ref None in
  (* What may outlive a region's call is never made again in place. *)
  let refilled = Hashtbl.create 8 and places = ref 0 in
  let original e = Option.value (Ranges.Nodes.find_opt origins e) ~default:e in
  let reused (e : expr) r =
    Ranges.Nodes.mem made (original e)
    && (match r with RRecord _ -> true | RArray h -> h <> RByte | _ -> false)
    && not (List.mem r !outlive)
  in
  (* [fresh], made again in what this place made the last time, [b], where [fits b]:
     [fill b] writes each part into it. *)
  let refilled_code ?dest r ~fits ~fill fresh =
    let b = name "b" in
    let take, fresh =
      match dest with
      | Some d -> (p "Obj.repr %s" d, fresh)
      | None ->
          let i = !places in
          incr places;
          (p "Rt.take %d" i, p "Rt.keep %d (%s)" i fresh)
    in
    (match r with RRecord k -> Hashtbl.replace refilled k () | _ -> ());
    p "(let %s = %s in if %s then (let %s : %s = Obj.obj %s in %s; %s) else %s)" b take
      (fits b) b (ocaml_type r) b (fill b) b fresh
  in
  (* The old value [e] is made again in, as a root's key holds it. *)
  let dest (e : expr) =
    match (!root, Ranges.Nodes.find_opt over (original e)) with
    | Some (f, i, old), Some (g, k) when f = g -> Some (read i k old)
    | _ -> None
  in
  (* A part written into a value made before: a pointer only where it changed,
     as writing one costs the collector. *)
  let write r get set v =
    match r with
    | RFloat | RSmall | RFixed _ | RBool | RUnit | RByte -> set v
    | _ ->
        let x = name "x" in
        p "(let %s = %s in if %s != %s then %s)" x v get x (set x)
  in
  (* [code] of [r] with the vector or map at [keys] copied, and each map on
     the way, as Value.copied does it. *)
  let rec copied_part r keys code =
    let x = name "r" in
    match (r, keys) with
    | RArray h, [] -> copied h code
    | RRecord i, [] -> p "(let %s = %s in %s)" x code (with_fields i x [])
    | RRecord i, k :: rest when List.mem_assoc k (Dynarray.get record_fields i) ->
        let part = copied_part (field_rep i k) rest (read i k x) in
        p "(let %s = %s in %s)" x code (with_fields i x [ (k, part) ])
    | RValue, _ ->
        p "(Value.copied %s [ %s ])" code (String.concat "; " (List.map (p "%S") keys))
    | _ -> code
  in
  (* [code] of [r] with each vector and map in it copied, through what keys
     and indexes reach, as a write can't reach further in place. *)
  let rec copied_all r code =
    let x = name "r" in
    match r with
    | RArray h when holds h ->
        p "(Array.map (fun %s -> %s) %s)" x (copied_all h x) code
    | RArray h -> copied h code
    | RRecord i ->
        let deep (k, _) =
          let r = field_rep i k in
          if holds r then Some (k, copied_all r (read i k x)) else None
        in
        let fields = List.filter_map deep (Dynarray.get record_fields i) in
        p "(let %s = %s in %s)" x code (with_fields i x fields)
    | RValue -> p "(Value.copied_all %s)" code
    | _ -> code
  and holds = function RArray _ | RRecord _ | RValue -> true | _ -> false in
  (* Whether a set or an update copies the vector or map at step [k] of its
     path, and as Value.change is told it. *)
  let copies (e : expr) k =
    match !(e.copies) with None -> true | Some cs -> List.mem (Level k) cs
  in
  let change_copies (e : expr) =
    match !(e.copies) with
    | None -> ""
    | Some cs ->
        let level = function Level k -> Some (string_of_int k) | _ -> None in
        let levels = List.filter_map level cs in
        p "~copies:(fun k -> List.mem k [ %s ]) " (String.concat "; " levels)
  in
  (* What an update's function is given, with the parts it writes copied. *)
  let given_old (e : expr) r code =
    List.fold_left
      (fun c -> function Arg (0, keys) -> copied_part r keys c | _ -> c)
      code (Option.value !(e.copies) ~default:[])
  in
  let named xs = String.concat "" (List.map (fun (x, c) -> p "let %s = %s in " x c) xs) in
  (* A native called at OCaml types, as it behaves in Builtins; None leaves the
     call to the native, through Value.t. *)
  let rec typed_native ?(result = RValue) ?(ranges = []) ?(loose = false) n
      (xs : (string * rep) list) =
    (* [loose]: the arithmetic the call is in keeps it to its type's bits. *)
    let wrap f code = if loose then code else wrap f code in
    (* A byte vector is an int array to every native but these. *)
    let xs =
      let takes =
        [ "count"; "empty?"; "take"; "drop"; "first" ]
      in
      if List.mem n takes then xs
      else
        List.map
          (function
            | c, (RArray RByte as r) -> (coerce r (RArray RSmall) c, RArray RSmall)
            | x -> x)
          xs
    in
    let both f = match xs with [ (a, _); (b, _) ] -> Some (f a b) | _ -> None in
    let named a k =
      let x = name "v" in
      p "(let %s = %s in %s)" x a (k x)
    in
    let compare op a b r =
      match r with
      | RInt ->
          p "(z_%s %s %s)"
            (match op with "<" -> "lt" | ">" -> "gt" | "<=" -> "leq" | _ -> "geq")
            a b
      | RStr -> p "(String.compare %s %s %s 0)" a b op
      | _ -> p "((%s : %s) %s %s)" a (ocaml_type r) op b
    in
    let small = List.exists (fun (_, r) -> r = RSmall) xs in
    match (n, List.map snd xs) with
    | ("+" | "-" | "*"), [ RSmall; RSmall ] when result = RSmall ->
        both (fun a b -> (p "(%s %s %s)" a n b, RSmall))
    | ("<" | ">" | "<=" | ">=" | "="), [ RSmall; RSmall ] ->
        both (fun a b -> (p "((%s : int) %s %s)" a n b, RBool))
    | ("max" | "min"), [ RSmall; RSmall ] ->
        both (fun a b ->
            ( named a (fun a ->
                  named b (fun b ->
                      p "(if (%s : int) %s %s then %s else %s)" a
                        (if n = "max" then ">=" else "<=")
                        b a b)),
              RSmall ))
    | "macro/negate", [ RSmall ] when result = RSmall ->
        Some (p "(- %s)" (fst (List.hd xs)), RSmall)
    | "abs", [ RSmall ] when result = RSmall ->
        Some (p "(abs %s)" (fst (List.hd xs)), RSmall)
    | ("bit/and" | "bit/or" | "bit/xor"), [ RSmall; RSmall ] when result = RSmall ->
        both (fun a b ->
            (p "(%s l%s %s)" a (String.sub n 4 (String.length n - 4)) b, RSmall))
    | "to-float", [ RSmall ] -> Some (p "(float_of_int %s)" (fst (List.hd xs)), RFloat)
    (* A Float the ranges keep finite needs no test. *)
    | "to-int", [ RFloat ] when result = RSmall -> (
        match ranges with
        | [ (k : Ranges.range) ] when (not k.nan) && Float.is_finite (k.hi -. k.lo) ->
            Some (p "(int_of_float %s)" (fst (List.hd xs)), RSmall)
        (* Kept finite but maybe NaN: only NaN, unequal to itself, needs the test. *)
        | [ (k : Ranges.range) ] when Float.is_finite (k.hi -. k.lo) ->
            let x = name "x" in
            Some
              ( p "(let %s = %s in if (%s : float) = %s then int_of_float %s else 0)" x
                  (fst (List.hd xs))
                  x x x,
                RSmall )
        | _ ->
            let x = name "x" in
            Some
              ( p "(let %s = %s in if Float.is_finite %s then int_of_float %s else 0)" x
                  (fst (List.hd xs))
                  x x,
                RSmall ))
    | "to-int", [ RSmall ] -> Some (fst (List.hd xs), RSmall)
    | ("to-u8" | "to-u16" | "to-u32" | "to-i8" | "to-i16" | "to-i32"), [ RSmall ] ->
        let f =
          match
            Num.of_name (String.uppercase_ascii (String.sub n 3 (String.length n - 3)))
          with
          | Fixed f -> f
          | _ -> assert false
        in
        Some (wrap f (fst (List.hd xs)), RFixed f)
    | "to-string", [ RSmall ] -> Some (p "(string_of_int %s)" (fst (List.hd xs)), RStr)
    | "count", [ RArray r ] when result = RSmall ->
        Some (p "(%s)" (length_of r (fst (List.hd xs))), RSmall)
    (* A shift by an amount the ranges keep small, as OCaml's; past 32 every
       bit is gone either way. One from 0 to 31 needs no test, and to the right
       keeps the value in its type's bits. *)
    | ("bit/shift-left" | "bit/shift-right"), [ RFixed f; RSmall ] -> (
        match ranges with
        | [ _; (k : Ranges.range) ] when k.lo >= 0. && k.hi < 32. ->
            both (fun a b ->
                ( (if n = "bit/shift-left" then wrap f (p "(%s lsl %s)" a b)
                   else p "(%s asr %s)" a b),
                  RFixed f ))
        | _ ->
            both (fun a b ->
                let x = name "x" and k = name "k" in
                let upto k = p "(if %s < 32 then %s else 32)" k k in
                let left k = wrap f (p "(%s lsl %s)" x (upto k))
                and right k = wrap f (p "(%s asr %s)" x (upto k)) in
                let ahead, back =
                  if n = "bit/shift-left" then (left, right) else (right, left)
                in
                ( p "(let %s = %s in let %s = %s in if %s >= 0 then %s else %s)" x a k
                    b k (ahead k)
                    (back (p "(- %s)" k)),
                  RFixed f )))
    (* A shift the ranges keep small is by an amount never negative; past 62
       nothing is left that a small result could hold. *)
    | ("bit/shift-left" | "bit/shift-right"), [ RSmall; RSmall ] when result = RSmall ->
        both (fun a b ->
            let x = name "x" and k = name "k" in
            ( p "(let %s = %s in let %s = %s in %s)" x a k b
                (if n = "bit/shift-left" then p "if %s < 63 then %s lsl %s else 0" k x k
                 else p "%s asr (if %s < 63 then %s else 63)" x k k),
              RSmall ))
    | ("bit/shift-left" | "bit/shift-right"), [ ((RInt | RSmall) as r); RSmall ] ->
        both (fun a b ->
            let a = if r = RSmall then p "(Z.of_int %s)" a else a in
            let x = name "x" and k = name "k" in
            let ahead, back =
              if n = "bit/shift-left" then ("left", "right") else ("right", "left")
            in
            let code =
              p "(let %s = %s in let %s = %s in if %s >= 0 then z_shift_%s %s %s else \
                 z_shift_%s %s (- %s))"
                x a k b k ahead x k back x k
            in
            if result = RSmall then (p "(Z.to_int %s)" code, RSmall) else (code, RInt))
    | "repeat", [ ((RSmall | RInt) as kr); r ] when result = RArray RByte ->
        both (fun k x ->
            let k = if kr = RInt then p "(Builtins.small %s)" k else k in
            ( p "(Bytes.make (max 0 %s) (Char.unsafe_chr %s))" k (coerce r RSmall x),
              RArray RByte ))
    | "repeat", [ RSmall; r ] ->
        both (fun k x -> (p "(Array.make (max 0 %s) %s)" k x, RArray r))
    (* The part of a vector they keep, copied as one piece. *)
    | ("take" | "drop"), [ ((RSmall | RInt) as kr); RArray r ] ->
        both (fun k v ->
            let k = if kr = RInt then p "(Builtins.small %s)" k else k in
            let a = name "a" and m = name "n" in
            let kept =
              if n = "take" then p "0 %s" m else p "%s (%s - %s)" m (length_of r a) m
            in
            ( p "(let %s = %s in let %s = max 0 (min (%s) %s) in %s.sub %s %s)" a v m
                (length_of r a) k
                (if r = RByte then "Bytes" else "Array")
                a kept,
              RArray r ))
    | "first", [ RArray r ]
      when match optional result with Some (_, r') -> elem r = r' | None -> false ->
        let v, _ = Option.get (optional result) and a = name "a" in
        Some
          ( p "(let %s = %s in if %s > 0 then %s else %s)" a (fst (List.hd xs))
              (length_of r a)
              (construct v "Some" [ get_at r a "0" ])
              (construct v "None" []),
            result )
    | "conj", [ RArray r; r' ] when r = r' ->
        both (fun v x -> (p "(Array.append %s [| %s |])" v x, RArray r))
    | "cons", [ r'; RArray r ] when r = r' ->
        both (fun x v -> (p "(Array.append [| %s |] %s)" x v, RArray r))
    (* Anything else on a small Int takes it as a Z.t. *)
    | _ when small ->
        typed_native ~result n
          (List.map
             (fun (c, r) -> if r = RSmall then (p "(Z.of_int %s)" c, RInt) else (c, r))
             xs)
    | ("+" | "-" | "*"), [ RInt; RInt ] ->
        both (fun a b ->
            ( p "(z_%s %s %s)"
                (match n with "+" -> "add" | "-" -> "sub" | _ -> "mul")
                a b,
              RInt ))
    | ("+" | "-" | "*"), [ RFloat; RFloat ] ->
        both (fun a b -> (p "(%s %s. %s)" a n b, RFloat))
    | ("+" | "-" | "*"), [ RFixed f; RFixed _ ] ->
        both (fun a b -> (wrap f (p "(%s %s %s)" a n b), RFixed f))
    | "/", [ RFloat; RFloat ] ->
        let sure = ranges <> [] && not (List.for_all Ranges.maybe_zero ranges) in
        both (fun a b ->
            ((if sure then p "(%s /. %s)" a b else p "(divide %s %s)" a b), RFloat))
    | "macro/negate", [ r ] -> (
        let a = fst (List.hd xs) in
        match r with
        | RInt -> Some (p "(Z.neg %s)" a, RInt)
        | RFloat -> Some (p "(Float.neg %s)" a, RFloat)
        | RFixed f -> Some (wrap f (p "(- %s)" a), r)
        | _ -> None)
    | ("<" | ">" | "<=" | ">="), [ r; r' ]
      when r = r' && match r with RInt | RFloat | RFixed _ | RStr -> true | _ -> false ->
        both (fun a b -> (compare n a b r, RBool))
    | "=", [ r; r' ] when r = r' -> (
        match r with
        | RInt -> both (fun a b -> (p "(z_equal %s %s)" a b, RBool))
        | RStr -> both (fun a b -> (p "(String.equal %s %s)" a b, RBool))
        | (RFloat | RFixed _ | RBool | RVariant _) when plain r ->
            both (fun a b -> (p "((%s : %s) = %s)" a (ocaml_type r) b, RBool))
        | _ -> None)
    | ("max" | "min"), [ RFloat; RFloat ] ->
        both (fun a b -> (p "(%s_num %s %s)" n a b, RFloat))
    | ("max" | "min"), [ r; r' ]
      when r = r' && match r with RInt | RFixed _ | RStr -> true | _ -> false ->
        both (fun a b ->
            ( named a (fun a ->
                  named b (fun b ->
                      p "(if %s then %s else %s)"
                        (compare (if n = "max" then ">=" else "<=") a b r)
                        a b)),
              r ))
    | "not", [ RBool ] -> Some (p "(not %s)" (fst (List.hd xs)), RBool)
    | "to-float", [ RInt ] -> Some (p "(z_to_float %s)" (fst (List.hd xs)), RFloat)
    | "to-float", [ RFixed _ ] -> Some (p "(float_of_int %s)" (fst (List.hd xs)), RFloat)
    | "to-int", [ RFloat ] ->
        let x = name "x" in
        Some
          ( p
              "(let %s = %s in if Float.abs %s < 0x1p62 then Z.of_int (int_of_float %s) \
               else Builtins.truncated %s)"
              x
              (fst (List.hd xs))
              x x x,
            RInt )
    | "to-int", [ RInt ] -> Some (fst (List.hd xs), RInt)
    | "to-int", [ RFixed _ ] -> Some (p "(Z.of_int %s)" (fst (List.hd xs)), RInt)
    | ("to-u8" | "to-u16" | "to-u32" | "to-i8" | "to-i16" | "to-i32"), [ r ] -> (
        let f =
          match
            Num.of_name (String.uppercase_ascii (String.sub n 3 (String.length n - 3)))
          with
          | Fixed f -> f
          | _ -> assert false
        in
        let a = fst (List.hd xs) in
        match r with
        | RFloat ->
            let low, high = Num.range f in
            let x = name "x" in
            Some
              ( p
                  "(let %s = %s in if Float.is_finite %s then if %s <= %h then %s else \
                   if %s >= %h then %s else int_of_float %s else 0)"
                  x a x x (Z.to_float low)
                  (p "(%s)" (Z.to_string low))
                  x (Z.to_float high) (Z.to_string high) x,
                RFixed f )
        (* A Z.t that fits an int is one, unboxed: Zarith keeps it so. *)
        | RInt ->
            let z = name "z" in
            Some
              ( p
                  "(let %s = %s in if Obj.is_int (Obj.repr %s) then %s else \
                   Rt.fixed_of_z Num.%s %s)"
                  z a z
                  (wrap f (p "(Obj.magic %s : int)" z))
                  (Num.name (Fixed f)) z,
                RFixed f )
        | RFixed _ -> Some (wrap f a, RFixed f)
        | _ -> None)
    | ("bit/and" | "bit/or" | "bit/xor"), [ RInt; RInt ] when result = RSmall ->
        let op = String.sub n 4 (String.length n - 4) in
        both (fun a b -> (p "(Z.to_int (z_log%s %s %s))" op a b, RSmall))
    | ("bit/and" | "bit/or" | "bit/xor"), [ RInt; RInt ] ->
        both (fun a b ->
            (p "(z_log%s %s %s)" (String.sub n 4 (String.length n - 4)) a b, RInt))
    | ("bit/and" | "bit/or" | "bit/xor"), [ RFixed f; RFixed _ ] ->
        both (fun a b ->
            (p "(%s l%s %s)" a (String.sub n 4 (String.length n - 4)) b, RFixed f))
    | "bit/not", [ RInt ] -> Some (p "(Z.lognot %s)" (fst (List.hd xs)), RInt)
    | "bit/not", [ RFixed f ] ->
        Some (wrap f (p "(lnot %s)" (fst (List.hd xs))), RFixed f)
    | ("bit/shift-left" | "bit/shift-right"), [ r; RInt ] -> (
        let dir = if n = "bit/shift-left" then "Z.one" else "Z.minus_one" in
        match r with
        | RInt -> both (fun a b -> (p "(Rt.shift_int %s %s %s)" dir a b, RInt))
        | RFixed f ->
            both (fun a b ->
                (p "(Rt.shift_fixed Num.%s %s %s %s)" (Num.name (Fixed f)) dir a b, r))
        | _ -> None)
    | "float/single", [ RFloat ] ->
        Some (p "(float_single %s)" (fst (List.hd xs)), RFloat)
    | ("round" | "floor" | "ceil" | "truncate" | "sqrt"), [ RFloat ] ->
        let f =
          match n with
          | "round" -> "Float.round"
          | "truncate" -> "Float.trunc"
          | f -> "Float." ^ f
        in
        Some (p "(%s %s)" f (fst (List.hd xs)), RFloat)
    | "abs", [ r ] -> (
        let a = fst (List.hd xs) in
        match r with
        | RInt -> Some (p "(Z.abs %s)" a, RInt)
        | RFloat -> Some (p "(Float.abs %s)" a, RFloat)
        | RFixed f when Num.signed f -> Some (wrap f (p "(abs %s)" a), r)
        | RFixed _ -> Some (a, r)
        | _ -> None)
    | ("quot" | "mod"), [ RInt; RInt ] ->
        both (fun a b -> (p "(Rt.%s_int %s %s)" n a b, RValue))
    | ("quot" | "mod"), [ RFixed f; RFixed _ ] ->
        both (fun a b ->
            (p "(Rt.%s_fixed Num.%s %s %s)" n (Num.name (Fixed f)) a b, RValue))
    | "string-append", [ RStr; RStr ] -> both (fun a b -> (p "(%s ^ %s)" a b, RStr))
    | "to-string", [ r ] -> (
        let a = fst (List.hd xs) in
        match r with
        | RStr -> Some (a, RStr)
        | RInt -> Some (p "(Z.to_string %s)" a, RStr)
        | RFloat -> Some (p "(Util.float_to_string %s)" a, RStr)
        | RBool -> Some (p "(string_of_bool %s)" a, RStr)
        | RFixed _ -> Some (p "(string_of_int %s)" a, RStr)
        | r -> Some (p "(Value.to_display %s)" (box r a), RStr))
    | "count", [ RArray r ] ->
        Some (p "(Z.of_int (%s))" (length_of r (fst (List.hd xs))), RInt)
    | "empty?", [ RArray r ] ->
        Some (p "(%s = 0)" (length_of r (fst (List.hd xs))), RBool)
    | "vector/concat", [ RArray r; RArray r' ] when r = r' ->
        both (fun a b -> (p "(Array.append %s %s)" a b, RArray r))
    | "nth", [ RArray r; RInt ] ->
        let x = name "x" in
        both (fun v i -> (p "(Rt.nth (fun %s -> %s) %s %s)" x (box r x) v i, RValue))
    (* A function given to one: as the vector's elements need it. *)
    | ("map" | "par/map"), [ (RFn ([ _ ], b) as fr); RArray a ] ->
        both (fun f v ->
            let f = coerce fr (RFn ([ a ], b)) f in
            ( p "(%s %s %s)" (if n = "map" then "Array.map" else "Rt.par_map") f v,
              RArray b ))
    (* A loop, its index an int where the function takes one. *)
    | "map-indexed", [ (RFn ([ ix; _ ], b) as fr); RArray a ] ->
        both (fun f v ->
            let ix = if ix = RSmall then RSmall else RInt in
            let f = coerce fr (RFn ([ ix; a ], b)) f in
            let g = name "f" and w = name "v" and r = name "r" and i = name "i" in
            let at k = p "(%s %s (Array.unsafe_get %s %s))" g (coerce RSmall ix k) w k in
            ( p
                "(let %s = %s in let %s = %s in if Array.length %s = 0 then [||] \
                 else let %s = Array.make (Array.length %s) %s in for %s = 1 to \
                 Array.length %s - 1 do Array.unsafe_set %s %s %s done; %s)"
                g f w v w r w (at "0") i w r i (at i) r,
              RArray b ))
    | ("filter" | "remove"), [ (RFn ([ _ ], _) as fr); RArray a ] ->
        both (fun f v ->
            let f = coerce fr (RFn ([ a ], RBool)) f in
            let keep =
              if n = "filter" then f else p "(let f = %s in fun x -> not (f x))" f
            in
            (p "(Rt.filter %s %s)" keep v, RArray a))
    | "reduce", [ (RFn ([ _; _ ], _) as fr); b; RArray a ] -> (
        match xs with
        | [ (f, _); (init, _); (v, _) ] ->
            Some
              (p "(Array.fold_left %s %s %s)" (coerce fr (RFn ([ b; a ], b)) f) init v, b)
        | _ -> None)
    | "range", [ RSmall; RSmall ] when result = RArray RSmall ->
        both (fun a b ->
            let x = name "a" in
            ( p "(let %s = %s in Array.init (max 0 (%s - %s)) (fun i -> %s + i))"
                x a b x x,
              RArray RSmall ))
    | "range", [ RInt; RInt ] ->
        both (fun a b -> (p "(Rt.range %s %s)" a b, RArray RInt))
    | "repeat", [ RInt; r ] ->
        both (fun k x ->
            (p "(Array.make (max 0 (Builtins.small %s)) %s)" k x, RArray r))
    | "sort", [ RArray ((RInt | RFloat | RStr | RFixed _) as r) ] ->
        let compare =
          match r with
          | RInt -> "Z.compare"
          | RFloat -> "Float.compare"
          | RStr -> "String.compare"
          | _ -> "Int.compare"
        in
        Some (p "(Rt.sorted %s %s)" compare (fst (List.hd xs)), RArray r)
    | _ -> None
  in
  (* A native used as a value, at OCaml types where its uses fix them. *)
  let native_value n (e : expr) =
    let lambda ps =
      let xs = List.map (fun r -> (name "x", r)) ps in
      Option.map
        (fun (code, r) ->
          let params = List.map (fun (x, r) -> p "(%s : %s)" x (ocaml_type r)) xs in
          (p "(fun %s -> %s)" (String.concat " " params) code, RFn (ps, r)))
        (typed_native (unversioned n) xs)
    in
    match (unversioned n, e.typed) with
    | ("+" | "-" | "*"), Use ([ Known t ], _) -> lambda [ num_rep t; num_rep t ]
    | ("macro/negate" | "abs"), Use ([ Known t ], _) -> lambda [ num_rep t ]
    | _, Type (Fun (ps, _, _)) when ps <> [] && not (List.mem RValue (List.map rep_of ps))
      ->
        lambda (List.map rep_of ps)
    | _ -> None
  in
  let loose = Ranges.Nodes.create 64 in
  (* Indexes a loop has checked against their vectors before it starts, and
     the names it gave those vectors there, by the reads. *)
  let unchecked = Ranges.Nodes.create 8 and hoisted = Ranges.Nodes.create 8 in
  (* The parts of a loop worked out before it starts, by the name each has
     there. *)
  let before_loop = Ranges.Nodes.create 8 in
  (* An Int compared with such a part, by its Float: the comparison, by the
     Int's whole number worked out from the Float, the Int and the test; that
     whole number, by the test and the Float. *)
  let compared = Ranges.Nodes.create 8 and bounds = Ranges.Nodes.create 8 in
  (* The parts of a loop's [body] that read only the names [fixed], through
     keys and Float arithmetic, which never fail, in the order they are worked
     out: each let's value that is one, its name then joining [fixed], and
     elsewhere each largest one that does arithmetic, and the whole number an
     Int within 2^53 made a Float is compared with in place of one. *)
  let fixed_parts fixed (body : expr) =
    let natives_in =
      List.filter (fun op -> Hashtbl.mem natives op && not (Rewrite.rebinds op body))
    in
    let ops = natives_in [ "+"; "-"; "*"; "/" ] in
    let tests = natives_in [ "<"; ">"; "<="; ">=" ] in
    let rec only fixed (e : expr) =
      match e.kind with
      | Var n -> List.mem n fixed
      | Int _ | Hex _ | Float _ -> rep_e e = RFloat
      | Get { record = r; _ } | Read { target = r; path = [ Key _ ] } -> (
          only fixed r
          && match rep_e r with RRecord _ -> true | _ -> false)
      | Call { func = { kind = Var op; _ }; args } ->
          List.mem op ops && rep_e e = RFloat && List.for_all (only fixed) args
      | _ -> false
    in
    let rec arith (e : expr) =
      match e.kind with Call _ -> true | _ -> List.exists arith (Ast.children e)
    in
    let to_float = natives_in [ "to-float" ] <> [] in
    let int_side (a : expr) =
      match a.kind with
      | Call { func = { kind = Var "to-float"; _ }; args = [ x ] }
        when to_float && rep_e x = RSmall && Ranges.safe (range x) ->
          Some x
      | _ -> None
    in
    let flip = function "<" -> ">" | ">" -> "<" | "<=" -> ">=" | _ -> "<=" in
    (* Each comparison's whole number is a node of its own, the same at each
       loop that works it out. *)
    let whole fixed (e : expr) =
      let side =
        match e.kind with
        | Call { func = { kind = Var op; _ }; args = [ a; b ] }
          when List.mem op tests -> (
            match (int_side a, int_side b) with
            | Some x, None when rep_e b = RFloat && only fixed b -> Some (x, op, b)
            | None, Some x when rep_e a = RFloat && only fixed a -> Some (x, flip op, a)
            | _ -> None)
        | _ -> None
      in
      match (side, Ranges.Nodes.find_opt compared e) with
      | None, _ -> []
      | Some _, Some (w, _, _) -> [ (w, None) ]
      | Some (x, op, f), None ->
          let w = { f with kind = f.kind } in
          Ranges.Nodes.replace bounds w (op, f);
          Ranges.Nodes.replace compared e (w, x, op);
          [ (w, None) ]
    in
    let rec go fixed (e : expr) =
      match e.kind with
      | Let { bindings = [ (b, v) ]; body; how = Names }
        when only fixed v
             && (match v.kind with Var _ | Int _ | Hex _ | Float _ -> false | _ -> true)
             && not (Rewrite.rebinds b.name body) ->
          (v, Some b.name) :: go (b.name :: fixed) body
      | _ when arith e && only fixed e -> [ (e, None) ]
      | Fn _ -> []
      | _ ->
          List.concat_map (go fixed) (Ast.children e) @ whole fixed e
    in
    go fixed body
  in
  (* Whether every call [e] makes to [fname] is the last thing it does, through
     ifs and lets, with all [arity] arguments. *)
  let rec last_only fname arity (e : expr) =
    let free x = not (List.mem fname (Ast.references x)) in
    match e.kind with
    | If { condition; then_branch; else_branch } ->
        free condition
        && last_only fname arity then_branch
        && last_only fname arity else_branch
    | Let { bindings = [ (_, { kind = Fn _; _ }) ]; how = Recursive; _ } -> free e
    | Let { bindings; body; _ } ->
        List.for_all (fun (_, v) -> free v) bindings && last_only fname arity body
    | Call { func = { kind = Var n; _ }; args } when n = fname ->
        List.length args = arity && List.for_all free args
    | _ -> free e
  in
  (* Loops called from one place. Where a caller keeps the record one gives
     back as a variable for each field, it is printed there with those as its
     own: no record is made for it to give. *)
  let once = Hashtbl.create 8 and uses = Rewrite.uses entries in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; _ }; _ }
        when Hashtbl.find_opt how n = Some (Direct (List.length l.params))
             && (not (Hashtbl.mem generics n))
             && Rewrite.called_once uses n l
             && last_only n (List.length l.params) l.body ->
          Hashtbl.replace once n l
      | _ -> ())
    entries;
  let rec refills g j =
    match Hashtbl.find_opt once g with
    | Some (l : lambda) -> passed_back ~into:refills g j (List.nth l.params j).name l.body
    | None -> false
  in
  (* The functions OCaml writes out where they are called, as they are printed. *)
  let inlined = Hashtbl.create 16 in
  (* Those, and functions called from one place, generic ones too, not loops:
     each can be printed where it is called, a generic one at the types of that
     call. *)
  let one_call = Hashtbl.create 8 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; _ }; _ }
        when Hashtbl.find_opt how n = Some (Direct (List.length l.params))
             && not (List.mem n (Ast.references l.body)) ->
          Hashtbl.replace one_call n l
      | _ -> ())
    entries;
  let at_calls g =
    match Hashtbl.find_opt one_call g with
    | Some (l : lambda) when Hashtbl.mem inlined g || Rewrite.called_once uses g l ->
        Some l
    | _ -> None
  in
  (* Where one of them only reads its parameter j by key, and a loop passes it
     back as itself, a record a caller holds as a variable for each field is
     given to it as those: it is printed there, by [looping] or [at_call]
     below, which print with [gen]. *)
  let loops g =
    match Hashtbl.find_opt once g with
    | Some l -> List.mem g (Ast.references l.body)
    | None -> false
  in
  let rec read_only ?(seen = []) g j =
    let l = match Hashtbl.find_opt once g with None -> at_calls g | l -> l in
    let typed (l : lambda) =
      match Hashtbl.find_opt reps g with
      | Some (_, RFn (ps, _)) -> List.length ps = List.length l.params
      | _ -> not (loops g)
    in
    (* It may give it to one that only reads it by key, too, as a rotation
       gives its vector to a cross product. *)
    let into h i =
      (h = g && i = j) || ((not (List.mem h seen)) && read_only ~seen:(g :: seen) h i)
    in
    match l with
    | Some (l : lambda) when j < List.length l.params && typed l ->
        let x = (List.nth l.params j).name in
        (not (Rewrite.rebinds x l.body)) && only_keys ~into x l.body
    | _ -> false
  in
  (* What a call [e] to one not a loop runs, its copy at the call's types if it
     is generic: its lambda and its parameters' and result's representations;
     none for one being printed at a call already, which may call it again. *)
  let printing = ref [] in
  let callee (e : expr) =
    match e.kind with
    | Call { func = { kind = Var g; _ } as func; args }
      when at_calls g <> None && not (List.mem g !printing) -> (
        match (copy_of func g (Some args), Hashtbl.find_opt reps g) with
        | Some (f, _, RFn (ps, r)), _ ->
            Option.map (fun l -> (g, l, ps, r)) (Hashtbl.find_opt copy_lambdas f)
        | None, Some (_, RFn (ps, r)) when List.length ps = List.length args ->
            Some (g, Option.get (at_calls g), ps, r)
        | _ -> None)
    | _ -> None
  in
  (* Whether [e] is a record made at each of its ends, through ifs, lets and
     calls to those functions that can be printed there; or, at one end of an
     if whose other end makes it, a name for such a record, whose fields are
     read there, as a projection gives a zero point behind the camera. *)
  let rec made_at_ends ?(seen = []) (e : expr) =
    match (e.kind, rep_e e) with
    | Record _, RRecord _ -> true
    | If { then_branch = t; else_branch = f; _ }, RRecord _ ->
        let named (x : expr) =
          match x.kind with Var _ -> rep_e x = rep_e e | _ -> false
        in
        let made = made_at_ends ~seen in
        (made t && made f) || (made t && named f) || (named t && made f)
    | Let { bindings = [ (_, v) ]; body; how = Names | Changes }, _ ->
        (not (Ranges.Nodes.mem kept v)) && made_at_ends ~seen body
    | Call _, RRecord _ -> (
        match callee e with
        | Some (g, l, _, _) ->
            (not (List.mem g seen)) && made_at_ends ~seen:(g :: seen) l.body
        | None -> false)
    | _ -> false
  in
  let fielded env (a : expr) =
    match a.kind with
    | Var n -> (
        match List.assoc_opt n env with
        | Some (c, _) -> Hashtbl.mem scalars c
        | None -> false)
    | _ -> false
  in
  (* Whether a call to [g] gives a map it only reads by key as variables for its
     fields: those its caller holds, or, but to a loop, new ones the map is
     worked out into where it is made. *)
  let fields_given env g args (e : expr) =
    let given j (q, a) =
      (match q with RRecord _ -> q = rep_e a | _ -> false)
      && read_only g j
      && (fielded env a || made_at_ends a)
    in
    if loops g then
      Option.fold ~none:false ~some:(read_only g) (Rewrite.only_one (fielded env) args)
    else
      match callee e with
      | Some (_, _, ps, _) -> List.exists Fun.id (List.mapi given (List.combine ps args))
      | None -> false
  in
  (* A record [ri] held as a variable for its order and one for each field,
     references each end that makes it sets: its code, its variables and the
     references. *)
  let held ri =
    let o = name "p" and fields = Dynarray.get record_fields ri in
    let vars = List.map (fun (k, _) -> (k, name "p")) fields in
    let unset k = if field_rep ri k = RFloat then "0." else "(unset ())" in
    let start (k, x) = p "let %s = ref %s in " x (unset k) in
    let code = itself (ri, o, vars) in
    Hashtbl.replace scalars code (List.map (fun (k, x) -> (k, "!" ^ x)) vars);
    ( code,
      (ri, o, vars),
      p "let %s = ref %s in %s" o
        (if all_floats ri then "0." else "(unset ())")
        (String.concat "" (List.map start vars)) )
  in
  let written_out = ref (fun _ _ _ _ -> assert false) in
  (* A function whose every end makes its record again in place: that record's
     type and keys. *)
  let root_of fname r =
    match (Hashtbl.find_opt roots fname, r) with
    | Some keys, RRecord i when not (List.mem r !outlive) -> Some (i, keys)
    | _ -> None
  in
  (* Its body, which first takes the record it made the last time, as [old]. *)
  let take_old rooted old r body =
    match rooted with
    | None -> body
    | Some (i, keys) ->
        let k = !places in
        let unset k = if field_rep i k = RFloat then "0." else "unset ()" in
        incr places;
        Hashtbl.replace refilled i ();
        p "(let %s = let b = Rt.take %d in if Obj.is_block b then (Obj.obj b : %s) else \
           Rt.keep %d %s in %s)"
          old k (ocaml_type r) k
          (built i (order i keys) (List.map (fun k -> (k, unset k)) keys))
          body
  in
  (* A body whose lets' values its function is done with when it returns: it
     marks where each place is as it starts and goes back there as it ends. *)
  let marked fname body =
    if not (Hashtbl.mem regions fname) then body
    else
      let m = name "m" and x = name "x" in
      p "(let %s = Rt.mark () in let %s = %s in Rt.back %s; %s)" m x body m x
  in
  let rec gen env (e : expr) : string * rep =
    (* OCaml computes a call's arguments, and a list's items, right to left, and
       Vastra in the order written: when one of them acts, or may write in
       place what another reads, each is named first, in order. *)
    let ordered ?wants ?compiled items k =
      let compiled =
        match (compiled, wants) with
        | Some c, _ -> c
        | None, Some rs -> List.map2 (fun r x -> (want env r x, r)) rs items
        | None, None -> List.map (gen env) items
      in
      if List.length items > 1 && List.exists (fun x -> acts x || writes x) items then
        let names = List.map (fun _ -> name "a") items in
        let lets = List.map2 (fun n (c, _) -> p "let %s = %s in " n c) names compiled in
        let code, r = k (List.map2 (fun n (_, r) -> (n, r)) names compiled) in
        (p "(%s%s)" (String.concat "" lets) code, r)
      else k compiled
    in
    let boxed xs = String.concat "; " (List.map (fun (c, r) -> box r c) xs) in
    let steps path =
      String.concat "; "
        (List.map
           (function
             | Key (k, _) -> p "Value.Key %S" k
             | At x -> p "Value.At %s" (want env RValue x))
           path)
    in
    match e.kind with
    | _ when Ranges.Nodes.length before_loop > 0 && Ranges.Nodes.mem before_loop e ->
        Ranges.Nodes.find before_loop e
    | _ when Ranges.Nodes.length bounds > 0 && Ranges.Nodes.mem bounds e ->
        let op, f = Ranges.Nodes.find bounds e in
        ( p "(int_%s %s %s)"
            (if op = ">" || op = "<=" then "down" else "up")
            (if op = ">" || op = ">=" then "max_int" else "min_int")
            (want env RFloat f),
          RSmall )
    | Call _
      when match Ranges.Nodes.find_opt compared e with
           | Some (w, _, _) -> Ranges.Nodes.mem before_loop w
           | None -> false ->
        let w, x, op = Ranges.Nodes.find compared e in
        let k = fst (Ranges.Nodes.find before_loop w) in
        (p "((%s : int) %s %s)" (want env RSmall x) op k, RBool)
    | Int n | Hex n -> (
        match e.typed with
        | Literal (Known Num.Int) when rep_e e = RSmall ->
            (p "(%s)" (Z.to_string n), RSmall)
        | Literal (Known Num.Int) -> (z n, RInt)
        | Literal (Known Num.Float) -> (p "(%h)" (Z.to_float n), RFloat)
        | Literal (Known (Fixed f)) -> (p "(%d)" (fixed_int f (Num.of_z f n)), RFixed f)
        | Literal (Hidden v) -> (p "(Value.literal %s %s)" (told v) (z n), RValue)
        | _ -> (z n, RInt))
    | Float f -> (p "(%h)" f, RFloat)
    | Bool b -> (p "%b" b, RBool)
    | Str s -> (p "%S" s, RStr)
    | Keyword k -> (p "(Value.Keyword %S)" k, RValue)
    | Var n -> (
        match (e.typed, List.assoc_opt n env) with
        | Told_type s, _ -> (p "(Json.told %s %s)" (shape s) (fst (global n)), RValue)
        | Use _, Some (code, RValue) -> (at env e code, RValue)
        | _, Some local -> local
        | _ when Analyze.is_upper n && not (Hashtbl.mem natives n) -> (
            match rep_e e with
            | RVariant i -> (construct i n [], RVariant i)
            | RFn (ps, RVariant i) as r ->
                let xs = List.map (fun _ -> name "x") ps in
                (p "(fun %s -> %s)" (params xs) (construct i n xs), r)
            | _ -> global n)
        | _ when Hashtbl.mem literals n -> gen env (Hashtbl.find literals n)
        | _ when Hashtbl.mem natives n -> (
            match native_value n e with
            | Some v -> v
            | None -> (at env e (fst (global n)), RValue))
        | _ -> (
            match copy_of e n None with
            | Some (f, _, r) -> (f, r)
            | None -> (
                match e.typed with
                | Use _ -> (at env e (fst (global n)), RValue)
                | _ -> global n)))
    | Vector items -> (
        match rep_e e with
        | RArray r as a when reused e a && items <> [] ->
            ordered items (fun xs ->
                let xs = List.map (fun (c, h) -> (name "y", coerce h (elem r) c)) xs in
                let at b j = p "Array.unsafe_get %s %d" b j in
                let fill b =
                  String.concat "; "
                    (List.mapi
                       (fun j (y, _) ->
                         write r (at b j) (p "Array.unsafe_set %s %d %s" b j) y)
                       xs)
                in
                ( p "(%s%s)" (named xs)
                    (refilled_code ?dest:(dest e) a
                       ~fits:(fun b ->
                         p "Obj.is_block %s && Obj.size %s = %d" b b (List.length xs))
                       ~fill
                       (p "[| %s |]" (String.concat "; " (List.map fst xs)))),
                  a ))
        | RArray r ->
            ordered items (fun xs ->
                let item (c, h) = coerce h (elem r) c in
                let items = String.concat "; " (List.map item xs) in
                let made = p "[| %s |]" items in
                ((if r = RByte then p "(bytes_of %s)" made else made), RArray r))
        | _ -> ordered items (fun xs -> (p "(Value.Vector [| %s |])" (boxed xs), RValue)))
    | Record fields -> (
        match rep_e e with
        | RRecord i as r when reused e r ->
            let o = order i (List.map fst fields) in
            ordered (List.map snd fields) (fun vs ->
                let typed (k, _) (c, h) = (name "y", coerce h (field_rep i k) c) in
                let xs = List.map2 typed fields vs in
                let fill b =
                  String.concat "; "
                    (List.map2
                       (fun (k, _) (y, _) ->
                         write (field_rep i k) (read i k b) (p "%s <- %s" (read i k b)) y)
                       fields xs)
                in
                let again =
                  match !root with
                  | Some (f, j, old)
                    when j = i && Ranges.Nodes.find_opt ending (original e) = Some f ->
                      p "(%s; %s)" (fill old) old
                  | _ ->
                      refilled_code ?dest:(dest e) r ~fits:(p "Obj.is_block %s") ~fill
                        (built i o (List.map2 (fun (k, _) (y, _) -> (k, y)) fields xs))
                in
                (p "(%s%s)" (named xs) again, r))
        | RRecord i ->
            let o = order i (List.map fst fields) in
            let wants = List.map (fun (k, _) -> field_rep i k) fields in
            ordered ~wants (List.map snd fields) (fun vs ->
                let set (k, _) (c, h) = (k, coerce h (field_rep i k) c) in
                (built i o (List.map2 set fields vs), RRecord i))
        | _ ->
            let field (k, _) (c, h) = p "(%S, %s)" k (box h c) in
            ordered (List.map snd fields) (fun vs ->
                ( p "(Value.Record [| %s |])"
                    (String.concat "; " (List.map2 field fields vs)),
                  RValue )))
    | Get { key; record } -> (
        match gen env record with
        | c, RRecord i -> (read i key c, field_rep i key)
        | c, h -> (p "(Rt.get %S %s)" key (box h c), RValue))
    | Read { target; path } -> (
        let c, h = gen env target in
        match (keys_only h path, indexed h path) with
        | Some (code, r), _ -> (code c, r)
        | None, Some (arr, steps, r)
          when match optional (rep_e e) with
               | Some (_, r') -> elem r = r'
               | None -> false ->
            let v, _ = Option.get (optional (rep_e e)) and a = vector (arr c) in
            let some x = construct v "Some" [ x ] in
            let none _ = construct v "None" [] in
            ( p "(let %s = %s in %s)" a (arr c)
                (slots env a steps ~inside:some ~outside:none),
              RVariant v )
        | None, Some (arr, steps, r) ->
            let a = vector (arr c) in
            let some x = p "Rt.some %s" (box (elem r) x) in
            ( p "(let %s = %s in %s)" a (arr c)
                (slots env a steps ~inside:some ~outside:(fun _ -> "Rt.none")),
              RValue )
        | None, None -> (p "(Value.get %s [ %s ])" (box h c) (steps path), RValue))
    | Set _ when List.length (snd (set_chain e)) >= 2 -> (
        let base, sets = set_chain e in
        match rep_e e with
        | RRecord i ->
            let x = name "r" and vs = List.map (fun _ -> name "v") sets in
            let value v (k, x) = p "let %s = %s in " v (want env (field_rep i k) x) in
            (* A key set twice keeps the last value; each is still made, in order. *)
            let fields =
              List.rev
                (List.fold_left2
                   (fun acc v (k, _) -> (k, v) :: List.remove_assoc k acc)
                   [] vs sets)
            in
            (* Each set but the first writes what the one before made. *)
            let rec first (s : expr) n =
              match s.kind with
              | Set { target; _ } when n > 1 -> first target (n - 1)
              | _ -> s
            in
            let made =
              if copies (first e (List.length sets)) 0 then with_fields i x fields
              else (
                Hashtbl.replace refilled i ();
                p "%s; %s"
                  (String.concat "; " (List.map (fun (k, v) -> set_field i k x v) fields))
                  x)
            in
            ( p "(let %s = %s in %s%s)" x (want env (RRecord i) base)
                (String.concat "" (List.map2 value vs sets))
                made,
              RRecord i )
        | _ -> assert false)
    | Set { target; path; value } -> (
        let c, h = gen env target in
        (* A set may give the value another type: a map's one key, or else a
           Value.t. *)
        match
          if rep_e e = h then
            changed ~copies:(copies e) env h path (fun _ r -> want env r value) ~adds:true
          else None
        with
        | Some change -> (change c, h)
        | None when rebuilt h (rep_e e) path (fun _ _ r -> want env r value) <> None ->
            ( Option.get (rebuilt h (rep_e e) path (fun _ _ r -> want env r value)) c,
              rep_e e )
        | None ->
            ( p "(Value.change %s~adds:true %s [ %s ] (fun _ -> %s))" (change_copies e)
                (box h c) (steps path) (want env RValue value),
              RValue ))
    | Update { target; path; func } -> (
        let f = name "f" in
        let fc, fr = gen env func in
        let c, h = gen env target in
        (* A native is called at the types of what it is given: sort on an int
           array gives one, with no Z.t array made between. *)
        let native old was r =
          match func.kind with
          | Var n
            when (not (List.mem_assoc n env))
                 && Hashtbl.mem natives n
                 && match func.typed with Told_type _ -> false | _ -> true ->
              Option.map
                (fun (code, h) -> coerce h r code)
                (typed_native ~result:r (unversioned n) [ (old, was) ])
          | _ -> None
        in
        let called = ref false in
        let update' old was r =
          let old = given_old e was old in
          match (native old was r, fr) with
          | Some code, _ -> code
          | None, RFn ([ a ], b) ->
              called := true;
              coerce b r (call f [ coerce was a old ])
          | None, _ ->
              called := true;
              unbox r (p "(Rt.apply %s [ %s ])" f (box was old))
        in
        let update old r = update' old r r in
        let bound code = if !called then p "(let %s = %s in %s)" f fc code else code in
        match
          if rep_e e = h then changed ~copies:(copies e) env h path update ~adds:false
          else None
        with
        | Some change -> (bound (change c), h)
        | None when rebuilt h (rep_e e) path update' <> None ->
            (bound (Option.get (rebuilt h (rep_e e) path update') c), rep_e e)
        | None ->
            ( p
                "(let %s = %s in Value.change %s~adds:false %s [ %s ] (function Some old \
                 -> Rt.apply %s [ %s ] | None -> Rt.internal \"update added a step\"))"
                f (box fr fc) (change_copies e) (box h c) (steps path) f
                (given_old e RValue "old"),
              RValue ))
    | Change { target = { kind = Var n; _ }; value } ->
        (p "(g_%s := %s)" (mangle n) (want env (cell_rep n) value), RUnit)
    | Change _ -> raise (Unsupported ("set! of what is not a name", e.span))
    | Send x -> (p "(Value.send %s)" (want env RValue x), RUnit)
    | Copy { value; keys; all; rerun } ->
        let c, h = gen env value in
        let copy = if all then copied_all h c else copied_part h keys c in
        ((if rerun then p "(if once then %s else %s)" c copy else copy), h)
    | Fn l -> (
        match fn_signature e l with
        | Some (reps, r) ->
            let env' =
              List.map2 (fun (b : binding) r -> (b.name, (local b.name, r))) l.params reps
              @ env
            in
            let args =
              List.map2
                (fun (b : binding) r -> p "(%s : %s)" (local b.name) (ocaml_type r))
                l.params reps
            in
            (p "(fun %s -> %s)" (params args) (want env' r l.body), RFn (reps, r))
        | None ->
            ( generic e
                (p "(Value.Builtin { builtin_name = \"\"; run = %s })"
                   (lambda (telling e env) l)),
              RValue ))
    (* A local function that calls itself: a generic one is told its
       types first, and then calls itself at those types. *)
    | Let { bindings = [ (b, ({ kind = Fn l; _ } as fn)) ]; body; how = Recursive }
      when fn_signature fn l <> None ->
        let self = local b.name in
        let ps, r = Option.get (fn_signature fn l) in
        let env = (b.name, (self, RFn (ps, r))) :: env in
        let lam, _ = gen env fn in
        let bc, br = gen env body in
        (* As a top-level one, one that takes or gives a Float and calls no
           function OCaml writes out where it is called, and boxes no Float. *)
        let calls n =
          (match Hashtbl.find_opt how n with Some (Direct _) -> true | _ -> false)
          || match List.assoc_opt n env with Some (_, RFn _) -> true | _ -> false
        in
        let inline =
          List.mem RFloat (r :: ps) && not (List.exists calls (Ast.references l.body))
        in
        ( p "(let%s %s = %s in %s)" (if inline then "[@inline]" else " rec") self lam bc,
          br )
    | Let { bindings = [ (b, ({ kind = Fn l; _ } as fn)) ]; body; how = Recursive } ->
        let self = local b.name and env = (b.name, (local b.name, RValue)) :: env in
        let bc, br = gen env body in
        ( p "(let %s = %s in %s)" self
            (generic fn
               (p "(let rec %s = Value.Builtin { builtin_name = %S; run = %s } in %s)"
                  self b.name
                  (lambda (telling fn env) l)
                  self))
            bc,
          br )
    (* A let whose map an if makes, or a let or a call printed here, read only
       by its keys: a variable for each field and one for its order, which each
       end sets. *)
    | Let
        { bindings = [ (b, ({ kind = If _ | Let _ | Call _; _ } as v)) ];
          body;
          how = Names | Changes;
        }
      when made_at_ends v && only_keys ~into:read_only b.name body ->
        let ri = match rep_e v with RRecord ri -> ri | _ -> assert false in
        let code, fields, start = held ri in
        let bc, br = gen ((b.name, (code, RRecord ri)) :: env) body in
        (p "(%s%s; %s)" start (into fields env v) bc, br)
    (* A let whose map is written out, read only by its keys and by loops that
       only read it: a variable for each field, worked out in order. *)
    | Let { bindings = [ (b, ({ kind = Record fs; _ } as v)) ]; body; how = Names }
      when (match rep_e v with RRecord _ -> true | _ -> false)
           && (not (Ranges.Nodes.mem kept v))
           && (not (Rewrite.rebinds b.name body))
           && only_keys ~into:read_only b.name body ->
        let ri = match rep_e v with RRecord ri -> ri | _ -> assert false in
        let vars = List.map (fun (k, _) -> (k, name "f")) fs in
        let code = built ri (order ri (List.map fst fs)) vars in
        Hashtbl.replace scalars code vars;
        let value (k, v) =
          p "let %s = %s in " (List.assoc k vars) (want env (field_rep ri k) v)
        in
        (* What such a loop works out from the map alone before its first turn
           is worked out here, once, not at each of its starts. *)
        let looping = ref [] in
        let taken g j =
          read_only g j && ((if loops g then looping := (g, j) :: !looping); true)
        in
        ignore (only_keys ~into:taken b.name body);
        let lifted (g, j) =
          let l = Hashtbl.find once g in
          let x = (List.nth l.params j).name in
          let each (env, parts) (v, bound) =
            let c, r = gen env v and y = name "fixed" in
            let env = match bound with Some n -> (n, (y, r)) :: env | None -> env in
            (env, parts @ [ (v, y, r, c) ])
          in
          let env = (x, (code, RRecord ri)) :: env in
          snd (List.fold_left each (env, []) (fixed_parts [ x ] l.body))
        in
        let parts = List.concat_map lifted !looping in
        List.iter (fun (v, y, r, _) -> Ranges.Nodes.replace before_loop v (y, r)) parts;
        let bc, br = gen ((b.name, (code, RRecord ri)) :: env) body in
        List.iter (fun (v, _, _, _) -> Ranges.Nodes.remove before_loop v) parts;
        let part (_, y, _, c) = p "let %s = %s in " y c in
        ( p "(%s%s%s)"
            (String.concat "" (List.map value fs))
            (String.concat "" (List.map part parts))
            bc,
          br )
    | Let { bindings; body; _ } ->
        let rec chain env = function
          | [] -> gen env body
          | (b, v) :: rest ->
              let c, r = gen env v in
              let c =
                if Ranges.Nodes.mem kept v then p "(Rt.taking true (fun () -> %s))" c
                else c
              in
              let bc, br = chain ((b.name, (local b.name, r)) :: env) rest in
              (p "(let %s = %s in %s)" (local b.name) c bc, br)
        in
        chain env bindings
    (* The bindings run together: Builtins.parallel computes them. *)
    | Par_let { bindings; body } ->
        let case i (_, v) = p "| %d -> %s " i (want env RValue v) in
        let name i (b, _) = p "let %s = together.(%d) in " (local b.name) i in
        let env =
          List.map (fun (b, _) -> (b.name, (local b.name, RValue))) bindings @ env
        in
        let bc, br = gen env body in
        ( p
            "(let together = !Builtins.parallel %d (function %s| _ -> Rt.internal \
             \"par/let\") in %s%s)"
            (List.length bindings)
            (String.concat "" (List.mapi case bindings))
            (String.concat "" (List.mapi name bindings))
            bc,
          br )
    | If { condition; then_branch; else_branch } ->
        let r = rep_e e in
        ( p "(if %s then %s else %s)" (test env condition) (want env r then_branch)
            (want env r else_branch),
          r )
    (* A match on a vector's element, by Some and None, checks the index. *)
    | Match { scrutinee; clauses } when element_clauses env e scrutinee clauses <> None ->
        Option.get (element_clauses env e scrutinee clauses)
    | Call _ when Ast.delayed e <> None ->
        let body = Option.get (Ast.delayed e) in
        let made =
          if Ast.reruns body then "Builtins.rerun (fun once" else "Value.Task (fun"
        in
        (p "(%s k -> Builtins.run_task %s k))" made (want env RValue body), RValue)
    (* (to-int (floor x)) of a Float the ranges keep small truncates it, and
       takes one off where that went up, as C's floor_int does: no floor is
       called. *)
    | Call { func = { kind = Var "to-int"; _ }; args = [ ({ kind = Call c; _ } as f) ] }
      when c.func.kind = Var "floor"
           && (not (List.mem_assoc "to-int" env || List.mem_assoc "floor" env))
           && rep_e e = RSmall
           && (match c.args with [ x ] -> rep_e x = RFloat | _ -> false)
           &&
           let k = range f in
           (not k.nan) && Float.is_finite (k.hi -. k.lo) ->
        let y = name "y" and i = name "i" in
        ( p
            "(let %s = %s in let %s = int_of_float %s in \
             if (%s : float) < float_of_int %s then %s - 1 else %s)"
            y
            (want env RFloat (List.hd c.args))
            i y y i i i,
          RSmall )
    (* nth of a vector, where its Option is typed: the index checked. *)
    | Call { func = { kind = Var "nth"; _ }; args = [ _; _ ] }
      when (not (List.mem_assoc "nth" env))
           &&
           match (element env e, optional (rep_e e)) with
           | Some (_, _, r), Some (_, r') -> elem r = r'
           | _ -> false ->
        let c, steps, _ = Option.get (element env e)
        and v, _ = Option.get (optional (rep_e e)) in
        let a = vector c in
        let some x = construct v "Some" [ x ] in
        ( p "(let %s = %s in %s)" a c
            (slots env a steps ~inside:some ~outside:(fun _ -> construct v "None" [])),
          RVariant v )
    | Match { scrutinee; clauses } ->
        let c, h = gen env scrutinee and r = rep_e e in
        let typed =
          List.map (fun (pat, body) -> (typed_pattern h pat, (pat, body))) clauses
        in
        let unmatched = "| _ -> Rt.internal \"no clause matched\"" in
        let guard = function [] -> "" | tests -> " when " ^ String.concat " && " tests in
        if h <> RValue && List.for_all (fun (t, _) -> t <> None) typed then
          let clause (t, (_, body)) =
            let pattern, guards, binds = Option.get t in
            let env = List.map (fun (n, r) -> (n, (local n, r))) binds @ env in
            p "| %s%s -> %s" pattern (guard guards) (want env r body)
          in
          ( p "(match %s with %s %s)" c
              (String.concat " " (List.map clause typed))
              unmatched,
            r )
        else
          let value_type ((pat : pattern), _) = Option.map fst pat.takes in
          let matched = List.find_map value_type clauses in
          let clause (pat, body) =
            let guards = ref [] in
            let pattern = pattern guards pat in
            (* What a clause names is taken out of its Value.t once, where it is typed. *)
            let names = Analyze.pattern_vars pat |> List.map fst in
            let typed n =
              Option.fold (Rewrite.find_var n body) ~none:RValue ~some:rep_of
            in
            let unboxed =
              List.filter_map
                (fun n ->
                  match typed n with
                  | RValue -> None
                  | r -> Some (p "let %s = %s in " (local n) (unbox r (local n))))
                names
            in
            let env = List.map (fun n -> (n, (local n, typed n))) names @ env in
            let unboxed = String.concat "" unboxed in
            let test, body =
              match body.kind with
              | If { condition; then_branch; else_branch = { kind = Pass; _ } } ->
                  ([ p "(%s%s)" unboxed (want env RBool condition) ], then_branch)
              | _ -> ([], body)
            in
            (* The last clause of a match on types has no type, and names the value
               itself. *)
            let pattern, unboxed =
              match (matched, pat.takes, pat.pat) with
              | None, _, _ -> (pattern, unboxed)
              | _, Some _, _ -> (p "its, %s" pattern, unboxed)
              | _, _, PVar n -> ("_", p "let %s = whole in %s" (local n) unboxed)
              | _ -> ("_", unboxed)
            in
            let guards = Option.to_list (Option.map (taken env) pat.takes) @ !guards in
            p "| %s%s -> %s%s" pattern (guard (guards @ test)) unboxed (want env r body)
          in
          let whole, value =
            match matched with
            | None -> ("", box h c)
            | Some t ->
                ( p "let whole = %s in " (box h c),
                  p "Value.of_error %s whole" (type_code env t) )
          in
          ( p "(%smatch %s with %s %s)" whole value
              (String.concat " " (List.map clause clauses))
              unmatched,
            r )
    | Call { func = { kind = Var n; _ }; args }
      when Analyze.is_upper n && not (List.mem_assoc n env) -> (
        let fields =
          match rep_e e with
          | RVariant i -> List.assoc_opt n (Dynarray.get variant_ctors i)
          | _ -> None
        in
        match (rep_e e, fields) with
        | RVariant i, Some fields when List.length fields = List.length args ->
            ordered ~wants:fields args (fun xs ->
                (construct i n (List.map fst xs), RVariant i))
        | _ ->
            ordered
              ~wants:(List.map (fun _ -> RValue) args)
              args
              (fun xs -> (p "(Value.Ctor (%S, [ %s ]))" n (boxed xs), RValue)))
    (* Whether a function that acts on nothing holds for none of a vector: it
       may stop at the first it holds for, and nothing is kept. *)
    | Call
        {
          func = { kind = Var "empty?"; _ };
          args =
            [ { kind = Call { func = { kind = Var "filter"; _ }; args = [ f; v ] }; _ } ];
        }
      when (not (List.mem_assoc "empty?" env || List.mem_assoc "filter" env))
           && (match f.kind with Fn l -> not (acts l.body) | _ -> false)
           && match rep_e v with RArray r -> r <> RByte | _ -> false ->
        let r = match rep_e v with RArray r -> r | _ -> assert false in
        ordered ~wants:[ RFn ([ r ], RBool); rep_e v ] [ f; v ] (function
          | [ (f, _); (v, _) ] -> (p "(not (Array.exists %s %s))" f v, RBool)
          | _ -> assert false)
    | Call { func = { kind = Var (("map" | "map-indexed" | "reduce") as n); _ }; args }
      when (not (List.mem_assoc n env)) && loopable env n e args ->
        looped env n e args
    | Call { func = { kind = Var "repeat"; _ }; args = [ k; x ] }
      when Ranges.Nodes.mem drawn (original e)
           && (not (List.mem_assoc "repeat" env))
           && rep_e k = RSmall
           && match rep_e e with RArray h -> h <> RByte | _ -> false -> (
        match rep_e e with
        | RArray h as r -> (redrawn r (want env RSmall k) (want env h x), r)
        | _ -> assert false)
    | Call { func = { kind = Var n; typed; _ } as func; args }
      when (not (List.mem_assoc n env))
           && Hashtbl.mem natives n
           && match typed with Told_type _ -> false | _ -> true -> (
        (* Arithmetic on fixed-width Ints keeps to their bits at its end; what it
           takes from more of it, or from a to-u32 or the like, needn't. *)
        (match (unversioned n, rep_e e) with
        | ("+" | "-" | "*"), RFixed f ->
            let wraps = function
              | "+" | "-" | "*" | "to-u8" | "to-u16" | "to-u32" | "to-i8" | "to-i16"
              | "to-i32" ->
                  true
              | _ -> false
            in
            List.iter
              (fun (a : expr) ->
                match a.kind with
                | Call { func = { kind = Var m; _ }; _ }
                  when wraps (unversioned m)
                       && (not (List.mem_assoc m env))
                       && rep_e a = RFixed f ->
                    Ranges.Nodes.replace loose a ()
                | _ -> ())
              args
        | _ -> ());
        let typed xs =
          let ranges = List.map range args and loose = Ranges.Nodes.mem loose e in
          match typed_native ~result:(rep_e e) ~ranges ~loose (unversioned n) xs with
          | Some x -> x
          | None -> raise Exit
        in
        (* Printed once: a task's next step is an argument, so printing them
           again here doubled the work at each step of a chain. Wanted as a
           Value, an argument that isn't a name is its printing, boxed. *)
        let compiled = List.map (gen env) args in
        match ordered ~compiled args typed with
        | code -> code
        | exception Exit ->
            let boxed_arg (x : expr) (c, h) =
              match x.kind with
              | Var _ -> (want env RValue x, RValue)
              | _ -> (coerce h RValue c, RValue)
            in
            ordered
              ~compiled:(List.map2 boxed_arg args compiled)
              args
              (fun xs ->
                let f = at env func (fst (global n)) in
                (p "(Rt.apply %s [ %s ])" f (boxed xs), RValue)))
    | Call { func = { kind = Var "option/or"; _ }; args = [ o; d ] }
      when (not (List.mem_assoc "option/or" env)) && or_default env o d <> None ->
        Option.get (or_default env o d)
    | Call { func = { kind = Var g; _ }; args }
      when (not (List.mem_assoc g env)) && fields_given env g args e ->
        !written_out env g args e
    | Call { func = { kind = Var n; _ } as func; args }
      when (not (List.mem_assoc n env))
           && Hashtbl.find_opt how n = Some (Direct (List.length args)) -> (
        let typed f ps r =
          ordered ~wants:ps args (fun xs -> (call f (List.map fst xs), r))
        in
        match copy_of func n (Some args) with
        | Some (f, _, RFn (ps, r)) -> typed f ps r
        | _ -> (
            match Hashtbl.find_opt reps n with
            | Some (f, RFn (ps, r)) when List.length ps = List.length args -> typed f ps r
            | _ ->
                ordered args (fun xs ->
                    let xs = List.map (fun (c, h) -> box h c) xs in
                    (p "(%s %s)" (direct n) (params (types env func @ xs)), RValue))))
    | Call { func; args } ->
        ordered (func :: args) (function
          | (f, RFn (ps, r)) :: xs when List.length ps = List.length xs ->
              (call f (List.map2 (fun (c, h) p' -> coerce h p' c) xs ps), r)
          | (f, fr) :: xs -> (p "(Rt.apply %s [ %s ])" (box fr f) (boxed xs), RValue)
          | [] -> assert false)
    | Quote n ->
        ( p "(Value.Form (Marshal.from_string %S 0 : Reader.node))"
            (Marshal.to_string n []),
          RValue )
    | Quasi _ -> raise (Unsupported ("quasiquote in a compiled program", e.span))
    | Pass -> raise (Unsupported ("a clause that passes, on its own", e.span))
    | Await _ -> raise (Unsupported ("@ inside a macro", e.span))
    | Task_of ({ copies = { contents = Some cs }; _ } as x) when List.mem Once cs ->
        (p "(Builtins.at_once %s)" (want env RValue x), RValue)
    | Task_of x -> (want env RValue x, RValue)
    (* Lift puts Run only at a definition's top, which [statement] compiles. *)
    | Run _ -> raise (Unsupported ("a task run inside a value", e.span))
    | Platform _ -> raise (Unsupported ("a platform with both its clauses", e.span))
  and test env condition =
    match within_test condition with
    | Some xs -> within_code (want env) xs
    | None -> want env RBool condition
  (* [e], a record made at each of its ends through ifs and lets, into the
     variables of one kept as [fields]. *)
  and into ((ri, o, vars) as fields) env (e : expr) =
    match e.kind with
    | If { condition; then_branch; else_branch } ->
        p "(if %s then %s else %s)" (test env condition) (into fields env then_branch)
          (into fields env else_branch)
    (* A let on the way to an end, whose map such ends make, read only by its
       keys, is worked out into variables too, as a let printed by [gen] is. *)
    | Let { bindings = [ (b, v) ]; body; how = Names | Changes }
      when (match (v.kind, rep_e v) with
            | (If _ | Let _ | Call _ | Record _), RRecord _ -> true
            | _ -> false)
           && made_at_ends v
           && (not (Ranges.Nodes.mem kept v))
           && only_keys ~into:read_only b.name body ->
        let ri' = match rep_e v with RRecord i -> i | _ -> assert false in
        let code, held_fields, start = held ri' in
        p "(%s%s; %s)" start (into held_fields env v)
          (into fields ((b.name, (code, RRecord ri')) :: env) body)
    | Let { bindings = [ (b, v) ]; body; how = Names | Changes } ->
        let c, r = gen env v in
        p "(let %s = %s in %s)" (local b.name) c
          (into fields ((b.name, (local b.name, r)) :: env) body)
    | Record fs ->
        let set (k, v) =
          p "; %s := %s" (List.assoc k vars) (want env (field_rep ri k) v)
        in
        let keys = List.map fst fs in
        p "(%s := %s%s)" o (order ri keys) (String.concat "" (List.map set fs))
    | Var _ ->
        let r = name "r" in
        let set (k, x) = p "; %s := %s" x (read ri k r) in
        p "(let %s = %s in %s := %s.r%d'%s)" r (want env (RRecord ri) e) o r ri
          (String.concat "" (List.map set vars))
    | Call { args; _ } ->
        let h, l, ps, _ = Option.get (callee e) in
        let named, env = given env h l ps args in
        let codes =
          List.map (fun (b : binding) -> fst (List.assoc b.name env)) l.params
        in
        printing := h :: !printing;
        let body = given_lengths h l codes (fun () -> into fields env l.body) in
        printing := List.tl !printing;
        p "(%s%s)" named (marked h body)
    | _ -> assert false
  (* The arguments of a call to [g] printed where it is made, each named first,
     in order, but for a map [g] only reads by key, given as variables for its
     fields: those the caller holds, or new ones it is worked out into. *)
  and given env g (l : lambda) ps args =
    let each (named, bound) (j, ((b : binding), q, (a : expr))) =
      match rep_e a with
      | r when r = q && read_only g j && fielded env a ->
          (named, (b.name, gen env a) :: bound)
      | RRecord ri when RRecord ri = q && read_only g j && made_at_ends a ->
          let code, fields, start = held ri in
          (p "%s%s%s; " named start (into fields env a), (b.name, (code, q)) :: bound)
      | _ ->
          let x = name "a" in
          (p "%slet %s = %s in " named x (want env q a), (b.name, (x, q)) :: bound)
    in
    let xs = List.combine l.params (List.combine ps args) in
    let named, bound =
      List.fold_left each ("", []) (List.mapi (fun j (b, (q, a)) -> (j, (b, q, a))) xs)
    in
    (named, List.rev bound)
  (* [e]'s code as [r] holds it. A typed function wanted as a Value.t is its
     own, which prints with its name. *)
  (* A vector [r] of [n] times [x], made again, while a view draws, in what this
     place made the frame before. *)
  and redrawn r n x =
    let i = !draws and b = name "b" and k = name "n" and v = name "v" in
    incr draws;
    p "(let %s = %s in let %s = %s in let %s = Rt.take_drawn %d in \
       if Obj.is_block %s && Obj.size %s = %s then \
       (let %s : %s = Obj.obj %s in Array.fill %s 0 %s %s; %s) \
       else Rt.keep_drawn %d (Array.make (max 0 %s) %s))"
      k n v x b i b b k b (ocaml_type r) b b k v b i k v
  and want env r (e : expr) =
    match (r, e.kind) with
    (* A vector of one small value, wanted as an array of ints or of Z.t, is
       made as one. *)
    | ( RArray ((RSmall | RInt) as r),
        Call { func = { kind = Var "repeat"; _ }; args = [ k; x ] } )
      when (not (List.mem_assoc "repeat" env)) && rep_e k = RSmall ->
        if Ranges.Nodes.mem drawn (original e) then
          redrawn (RArray r) (want env RSmall k) (want env r x)
        else p "(Array.make (max 0 %s) %s)" (want env RSmall k) (want env r x)
    | RValue, Var n when (not (List.mem_assoc n env)) && Hashtbl.mem values n ->
        Hashtbl.find values n
    | RValue, Var n when Analyze.is_upper n && not (List.mem_assoc n env) ->
        fst (global n)
    | RValue, Var n
      when (not (List.mem_assoc n env))
           && Hashtbl.mem natives n
           && match e.typed with Told_type _ -> false | _ -> true ->
        at env e (fst (global n))
    | RValue, Var n when (not (List.mem_assoc n env)) && Hashtbl.mem generics n -> (
        match copy_of e n None with
        | Some (_, g, _) -> g
        | None ->
            let c, h = gen env e in
            coerce h r c)
    | RFn _, Var n when (not (List.mem_assoc n env)) && Hashtbl.mem generics n -> (
        let typed t = copy_of { e with typed = Type t } n None in
        match
          match copy_of e n None with
          | None -> Option.bind (type_of_rep r) typed
          | copy -> copy
        with
        | Some (f, _, h) -> coerce h r f
        | None ->
            let c, h = gen env e in
            coerce h r c)
    | _ ->
        let c, h = gen env e in
        coerce h r c
  (* map, map-indexed or reduce given a typed function written in place: a
     loop with the function's body inside, so no call boxes what it takes or
     gives, and over a range of small Ints, no vector is made. *)
  and loopable env n (e : expr) args =
    let fn (f : expr) k =
      match f.kind with
      | Fn l -> List.length l.params = k && fn_signature f l <> None
      | _ -> false
    in
    let vector v =
      counted env v <> None || match rep_e v with RArray _ -> true | _ -> false
    in
    let made = match rep_e e with RArray _ -> true | _ -> false in
    match (n, args) with
    | "map", [ f; v ] -> fn f 1 && vector v && made
    | "map-indexed", [ f; v ] -> fn f 2 && vector v && made
    | "reduce", [ f; _; v ] -> fn f 2 && vector v
    | _ -> false
  (* (range hi) or (range lo hi) of small Ints: its bounds. *)
  and counted env (v : expr) =
    match v.kind with
    | Call { func = { kind = Var "range"; _ }; args = bounds }
      when (not (List.mem_assoc "range" env))
           && (List.length bounds = 1 || List.length bounds = 2)
           && List.for_all (fun b -> rep_e b = RSmall) bounds ->
        Some bounds
    | _ -> None
  and looped env n (e : expr) args =
    let f, v = (List.hd args, List.nth args (List.length args - 1)) in
    let l = match f.kind with Fn l -> l | _ -> assert false in
    let reps, rb = Option.get (fn_signature f l) in
    let i = name "i" and lo = name "lo" and hi = name "hi" and a = name "v" in
    (* The loop over v: its start, and for each step the index from 0 and the
       element, as [k] is given them. *)
    let over k =
      match counted env v with
      | Some bounds ->
          let low, high =
            match bounds with
            | [ b ] -> ("0", want env RSmall b)
            | b :: c :: _ -> (want env RSmall b, want env RSmall c)
            | [] -> assert false
          in
          ( p "let %s = %s in let %s = %s in " lo low hi high,
            p "(max 0 (%s - %s))" hi lo,
            p "for %s = %s to %s - 1 do %s done" i lo hi
              (k (p "(%s - %s)" i lo) (i, RSmall)) )
      | None ->
          let code, r =
            match (gen env v, rep_e v) with
            | (c, RArray r), _ -> (c, r)
            | (c, h), (RArray r as want) -> (coerce h want c, r)
            | _ -> assert false
          in
          ( p "let %s = %s in " a code,
            length_of r a,
            p "for %s = 0 to %s - 1 do %s done" i (length_of r a)
              (k i (get_at r a i, elem r)) )
    in
    (* Reads in the body at the loop's index, of a vector made outside the
       loop: when each vector reaches as far as the index, checked once before
       the loop, a second loop reads them without checking. *)
    let index, reach =
      match (n, counted env v, l.params) with
      | "map-indexed", _, ix :: _ -> (Some ix.name, p "%s >= %s")
      | _, Some _, ps ->
          let x = List.nth ps (List.length ps - 1) in
          (Some x.name, fun len _ -> p "%s >= 0 && %s >= %s" lo len hi)
      | _ -> (None, fun _ _ -> "")
    in
    (* A vector made outside: through keys from names bound outside the loop,
       or from a name the body binds once to one, as an inlined call does. *)
    let rec outside aliases (x : expr) =
      let keys = List.for_all (function Key _ -> true | At _ -> false) in
      match x.kind with
      | Var m when List.mem_assoc m aliases -> Some (List.assoc m aliases)
      | Var m when not (Rewrite.rebinds m f) -> Some x
      | Get { record; key } ->
          let get r = { x with kind = Get { record = r; key } } in
          Option.map get (outside aliases record)
      | Read { target; path } when keys path ->
          let read t = { x with kind = Read { target = t; path } } in
          Option.map read (outside aliases target)
      | _ -> None
    in
    let rec reads aliases (x : expr) =
      match (x.kind, index) with
      | Let { bindings = [ (b, v) ]; body; how = Names }, _
        when outside aliases v <> None && not (Rewrite.rebinds b.name body) ->
          reads ((b.name, Option.get (outside aliases v)) :: aliases) body
      | Read { target; path = [ At ({ kind = Var j; _ } as at) ] }, Some ix
        when j = ix -> (
          match (outside aliases target, rep_e target) with
          | Some t, (RArray r as rt) -> [ (t, rt, r, x, at) ]
          | _ -> [])
      | _ -> List.concat_map (reads aliases) (Ast.children x)
    in
    let found =
      match index with
      | Some ix when not (Rewrite.rebinds ix l.body) -> reads [] l.body
      | _ -> []
    in
    let checked k =
      let start, length, loop = over k in
      let named = Hashtbl.create 4 in
      let lets = Buffer.create 64 in
      let vector (t, rt, r, read, at) =
        let code = want env rt t in
        let w =
          match Hashtbl.find_opt named code with
          | Some w -> w
          | None ->
              let w = name "w" in
              Hashtbl.add named code w;
              Buffer.add_string lets (p "let %s = %s in " w code);
              w
        in
        Ranges.Nodes.replace hoisted read (w, rt);
        Ranges.Nodes.replace unchecked at ();
        reach (length_of r w) length
      in
      if found = [] then (start, length, loop)
      else
        let needs = List.sort_uniq compare (List.map vector found) in
        let _, _, quick = over k in
        List.iter
          (fun (_, _, _, read, at) ->
            Ranges.Nodes.remove hoisted read;
            Ranges.Nodes.remove unchecked at)
          found;
        ( start,
          length,
          p "(%sif %s then (%s) else (%s))" (Buffer.contents lets)
            (String.concat " && " needs) quick loop )
    in
    (* A parameter the body never reads is not bound: OCaml keeps even an
       unused Value.t it boxes, at every turn of a loop. *)
    let bind env names =
      List.fold_left2
        (fun (lets, env) (b : binding) (code, have, want) ->
          if not (List.mem b.name (Ast.references l.body)) then (lets, env)
          else
            ( lets ^ p "let %s = %s in " (local b.name) (coerce have want code),
              (b.name, (local b.name, want)) :: env ))
        ("", env) l.params names
    in
    match (n, reps) with
    (* The total is what the reduce gives, whatever its start. *)
    | "reduce", [ ra; rx ] ->
        let b = rep_e e and acc = name "acc" in
        let init = want env b (List.nth args 1) in
        let start, _, loop =
          checked (fun _ (x, h) ->
              let lets, env = bind env [ (p "!%s" acc, b, ra); (x, h, rx) ] in
              p "%s%s := %s" lets acc (coerce rb b (want env rb l.body)))
        in
        (p "(let %s = ref %s in %s%s; !%s)" acc init start loop acc, b)
    | _ ->
        let made = rep_e e in
        let r = match made with RArray r -> r | _ -> assert false in
        let out = name "r" and again = reused e made in
        let start, length, loop =
          checked (fun j (x, h) ->
              let names =
                match reps with
                | [ ri; rx ] -> [ (j, RSmall, ri); (x, h, rx) ]
                | rx -> [ (x, h, List.hd rx) ]
              in
              let lets, env = bind env names in
              let v = coerce rb (elem r) (want env rb l.body) in
              lets
              ^ if again then write r (get_at r out j) (set_at r out j) v
                else set_at r out j v)
        in
        let array =
          match r with
          | RFloat -> p "Array.create_float (%s)" length
          | RByte -> p "Bytes.create (%s)" length
          | RSmall | RFixed _ -> p "Array.make (%s) 0" length
          | RBool -> p "Array.make (%s) false" length
          | RStr -> p "Array.make (%s) \"\"" length
          | RUnit -> p "Array.make (%s) ()" length
          | _ -> p "Array.make (%s) (unset ())" length
        in
        let array =
          match Ranges.Nodes.find_opt lending e with
          | Some buf ->
              let n = name "n" and b = name "b" in
              let fresh = p "(let %s = %s in %s := %s; %s)" b array buf b b in
              p "(let %s = %s in if Array.length !%s = %s then !%s else %s)" n length
                buf n buf fresh
          | None when again ->
              refilled_code ?dest:(dest e) made ~fill:(fun _ -> "()") array
                ~fits:(fun b -> p "Obj.is_block %s && Obj.size %s = %s" b b length)
          | None -> array
        in
        (p "(%slet %s = %s in %s; %s)" start out array loop out, made)
  (* A chain of sets of one key each on a record that keeps its type, as
     (-> g (set :a x) (set :b y)): the record it starts from and each key's
     value, in order, so one copy makes them all. *)
  and set_chain (e : expr) =
    match (e.kind, rep_e e) with
    | Set { target; path = [ Key (k, _) ]; value }, (RRecord _ as r)
      when rep_e target = r ->
        let base, sets = set_chain target in
        (base, sets @ [ (k, value) ])
    | _ -> (e, [])
  (* A set or update of a map's one key that gives the map another type: a new
     map of that type, its other keys carried over. [leaf] makes the key's new
     value from its old one and the old and new reps. *)
  and rebuilt h out path leaf =
    match (h, out, path) with
    | RRecord i, RRecord j, [ Key (key, _) ]
      when List.map fst (Dynarray.get record_fields i)
              = List.map fst (Dynarray.get record_fields j) ->
        Some
          (fun c ->
            let x = name "r" in
            let order =
              match (all_floats i, all_floats j) with
              | true, false -> p "(int_of_float %s.r%d')" x i
              | false, true -> p "(float %s.r%d')" x i
              | _ -> p "%s.r%d'" x i
            in
            let carry (k, r) =
              let old = read i k x in
              ( k,
                if k = key then leaf old (field_rep i k) r
                else coerce (field_rep i k) r old )
            in
            p "(let %s = %s in %s)" x c
              (built j order (List.map carry (Dynarray.get record_fields j))))
    | _ -> None
  (* A path of keys only, through typed records: its code, from the target's. *)
  and keys_only h path =
    match (h, path) with
    | _, [] -> Some (Fun.id, h)
    | RRecord i, Key (k, _) :: rest ->
        Option.map
          (fun (code, r) -> ((fun c -> code (read i k c)), r))
          (keys_only (field_rep i k) rest)
    | _ -> None
  (* A path of keys and indexes through typed records and vectors, with an
     index: the first vector's code from the target's; for each index, the
     index, its vector's rep and the next vector's code, or the value's, from
     the element's; and the value's rep. *)
  and indexed h path =
    let rec split keys = function
      | At i :: after -> Some (List.rev keys, i, after)
      | key :: after -> split (key :: keys) after
      | [] -> None
    in
    match split [] path with
    | Some (keys, i, after) -> (
        match keys_only h keys with
        | Some (code, RArray r) -> (
            match (keys_only r after, indexed r after) with
            | Some (read, v), _ -> Some (code, [ (i, r, read) ], v)
            | None, Some (inner, steps, v) -> Some (code, (i, r, inner) :: steps, v)
            | None, None -> None)
        | _ -> None)
    | None -> None
  (* The element of a vector an expression reads by index, a path or nth: the
     vector's code, the steps to the value as [indexed] gives them, and its rep. *)
  and element env (o : expr) =
    match o.kind with
    | Read { target; path } ->
        let c, h =
          match Ranges.Nodes.find_opt hoisted o with Some w -> w | None -> gen env target
        in
        Option.map (fun (arr, steps, r) -> (arr c, steps, r)) (indexed h path)
    | Call { func = { kind = Var "nth"; _ }; args = [ xs; i ] }
      when not (List.mem_assoc "nth" env) -> (
        match gen env xs with
        | c, RArray r -> Some (c, [ (i, r, Fun.id) ], r)
        | _ -> None)
    | _ -> None
  and element_clauses env (m : expr) scrutinee clauses =
    let clause c =
      List.find_map
        (fun ((pat : pattern), b) ->
          match pat.pat with PCtor (c', ps) when c' = c -> Some (ps, b) | _ -> None)
        clauses
    in
    match (clause "Some", clause "None", clauses) with
    | Some ([ x ], some), Some ([], none), [ _; _ ] -> (
        match (element env scrutinee, x.pat) with
        | Some (arr, steps, er), ((PVar _ | PWild) as named) ->
            let a = vector arr and r = rep_e m in
            let inside x =
              match named with
              | PVar n ->
                  p "let %s = %s in %s" (local n) x
                    (want ((n, (local n, elem er)) :: env) r some)
              | _ -> want env r some
            in
            let outside _ = want env r none in
            Some (p "(let %s = %s in %s)" a arr (slots env a steps ~inside ~outside), r)
        | None, PVar n when divided env scrutinee <> None ->
            let code, h = Option.get (divided env scrutinee) and r = rep_e m in
            let some = want ((n, (local n, h)) :: env) r some in
            Some (p "(let %s = %s in %s)" (local n) code some, r)
        | _ -> None)
    | _ -> None
  (* [index] into [a]: [inside] given it as an int, when it is one of a's; else
     [outside], given what tells whether it is just past the end. Inside, the
     index is checked already, so it reads and writes without OCaml's check. *)
  and slot env ?(r = RValue) a (index : expr) ~inside ~outside =
    let n = name "n" and i = name "i" in
    match gen env index with
    | c, RSmall when Ranges.Nodes.mem unchecked index || known_inside a index ->
        p "(let %s = %s in %s)" n c (inside n)
    | c, RSmall ->
        p "(let %s = %s in if %s >= 0 && %s < %s then (%s) else (%s))" n c n n
          (length_of r a) (inside n)
          (outside (fun length -> p "%s = %s" n length))
    | c, h ->
        p "(let %s = %s in match z_index %s (%s) with -1 -> (%s) | %s -> (%s))"
          n (coerce h RInt c) n (length_of r a)
          (outside (fun length -> p "Z.equal %s (Z.of_int (%s))" n length))
          i (inside i)
  (* The value at the end of [indexed]'s steps from vector [a]: [inside] given
     it when every index is inside its vector, else [outside]. *)
  and slots env a steps ~inside ~outside =
    match steps with
    | [ (i, r, read) ] ->
        slot env ~r a i ~inside:(fun j -> inside (read (get_at r a j))) ~outside
    | (i, r, read) :: rest ->
        slot env ~r a i ~outside ~inside:(fun j ->
            let b = name "a" in
            p "let %s = %s in %s" b
              (read (get_at r a j))
              (slots env b rest ~inside ~outside))
    | [] -> assert false
  and nonzero = function Some k -> not (Z.equal k Z.zero) | None -> false
  (* (mod a b) or (quot a b) by a number that isn't 0, which is always Some:
     what it holds, without the Option. *)
  and divided env (o : expr) =
    match o.kind with
    | Call { func = { kind = Var (("mod" | "quot") as op); _ }; args = [ a; b ] }
      when nonzero (divisor env b) -> (
        let k = Option.get (divisor env b) and negative = (range a).lo < 0. in
        match (gen env a, gen env b) with
        (* By -1, the smallest int's quotient is past the largest. *)
        | (a, RInt), _ when Z.fits_int k && not (Z.equal k Z.minus_one) ->
            let f =
              if op = "mod" then "erem" else if negative then "ediv" else "div"
            in
            Some (p "(z_%s %s (%s))" f a (Z.to_string k), RInt)
        | (a, RInt), _ ->
            Some (p "(Z.%s %s %s)" (if op = "mod" then "erem" else "ediv") a (z k), RInt)
        | (a, RSmall), _ when Z.fits_int k ->
            let x = name "x" and k = Z.to_string k in
            let value =
              if op = "mod" then
                p "(let %s = %s mod (%s) in if %s < 0 then %s + abs (%s) else %s)"
                  x a k x x k x
              else if negative then p "(ediv %s (%s))" a k
              else p "(%s / (%s))" a k
            in
            Some (value, RSmall)
        | (a, RFixed f), (b, RFixed _) ->
            let x = name "x" in
            let value =
              if op = "mod" then
                p "(let %s = %s mod %s in if %s < 0 then %s + abs %s else %s)" x a b x x b
                  x
              else if negative then p "(ediv %s %s)" a b
              else p "(%s / %s)" a b
            in
            Some (wrap f value, RFixed f)
        | _ -> None)
    (* By an int the ranges keep from 0, and from -1, whose quotient may not fit. *)
    | Call { func = { kind = Var (("mod" | "quot") as op); _ }; args = [ a; b ] }
      when (let k = range b in (not k.nan) && (k.lo >= 1. || k.hi <= -2.)) -> (
        let negative = (range a).lo < 0. in
        match (gen env a, gen env b) with
        | (a, RSmall), (b, RSmall) ->
            let x = name "x" and d = name "d" and m = name "m" in
            let value =
              if op = "mod" then
                p "let %s = %s mod %s in if %s < 0 then %s + abs %s else %s" m x d m m d m
              else if negative then p "ediv %s %s" x d
              else p "%s / %s" x d
            in
            Some (p "(let %s = %s in let %s = %s in %s)" x a d b value, RSmall)
        | _ -> None)
    | _ -> None
  (* A whole number written, or a name defined once as one. *)
  and divisor env (b : expr) =
    match b.kind with
    | Int k | Hex k -> Some k
    | Var n when not (List.mem_assoc n env) -> (
        match Hashtbl.find_opt literals n with
        | Some { kind = Int k | Hex k; _ } -> Some k
        | _ -> None)
    | _ -> None
  (* (option/or o d) where o is a vector's element, or a remainder by a number
     that isn't 0: the element or d, without the Option between. *)
  and or_default env (o : expr) d =
    match element env o with
    | Some (arr, steps, r) ->
        let a = vector arr in
        Some
          ( p "(let %s = %s in %s)" a arr
              (slots env a steps ~inside:Fun.id ~outside:(fun _ -> want env (elem r) d)),
            elem r )
    | None -> divided env o
  (* A set or update along a path through typed records and vectors: what makes
     the new value, from the target's code; [leaf] makes what goes at the end.
     As Value.change: a vector or a map is copied at the steps [copies] says,
     from [level], and else changed in place, an index
     outside leaves it as it was, but one just past its end, at the end of a
     set's path, adds. *)
  and changed ~copies ?(level = 0) env h path leaf ~adds =
    let deeper = changed ~copies ~level:(level + 1) env in
    match (h, path) with
    | _, [] -> Some (fun c -> leaf c h)
    (* A vector a map holds, set at an index inside it, with neither copied,
       changes in place: the map is given back as it is, with no test of what its
       key holds after. *)
    | RRecord i, [ Key (k, _); At index ]
      when adds
           && (not (copies level || copies (level + 1)))
           && match field_rep i k with RArray _ -> true | _ -> false ->
        let r = match field_rep i k with RArray r -> r | r -> r in
        Some
          (fun c ->
            let x = name "r" in
            let copy w = with_fields i x [ (k, w) ] in
            p "(let %s = %s in %s)" x c
              (set_last ~held:(x, copy) env r true (read i k x) index
                 (leaf "(assert false)" (elem r))))
    | RRecord i, Key (k, _) :: rest ->
        Option.map
          (fun inner c ->
            let x = name "r" in
            let old = read i k x in
            (* A new map, even when the key is given the value it holds: what
               comes after may write it in place. *)
            if copies level then
              let v = name "v" in
              p "(let %s = %s in let %s = %s in %s)" x c v (inner old)
                (with_fields i x [ (k, v) ])
            else (
              Hashtbl.replace refilled i ();
              p "(let %s = %s in %s; %s)" x c
                (write (field_rep i k) old (set_field i k x) (inner old))
                x))
          (deeper (field_rep i k) rest leaf ~adds)
    | RArray r, [ At index ] when adds ->
        let here = not (copies level) in
        Some (fun c -> set_last env r here c index (leaf "(assert false)" (elem r)))
    | RArray r, At index :: rest ->
        Option.map
          (fun inner c ->
            let a = vector c and b = name "b" in
            let outside past =
              if adds && rest = [] then
                let added = leaf "(assert false)" (elem r) in
                p "if %s then %s else %s"
                  (past (length_of r a))
                  (if r = RByte then
                     p "Bytes.cat %s (Bytes.make 1 (Char.unsafe_chr %s))" a added
                   else p "Array.append %s [| %s |]" a added)
                  a
              else a
            in
            let inside i =
              p "let %s = %s in %s; %s" b
                (if copies level then copied r a else a)
                (set_at r b i (inner (get_at r a i)))
                b
            in
            p "(let %s = %s in %s)" a c (slot env ~r a index ~inside ~outside))
          (deeper (elem r) rest leaf ~adds)
    | _ -> None
  (* A set at the last index of its path, into vector [c] of [r], [here] in
     place: [value] is made once, for the element there or for the end, where it
     adds. *)
  and set_last ?held env r here c index value =
    let a = vector c and b = name "b" and v = name "v" and n = name "n" in
    let length = length_of r a in
    let put i =
      p "let %s = %s in %s; %s" b (if here then a else copied r a) (set_at r b i v) b
    in
    let added =
      if r = RByte then p "Bytes.cat %s (Bytes.make 1 (Char.unsafe_chr %s))" a v
      else p "Array.append %s [| %s |]" a v
    in
    (* [held]: the map [x] holding the vector, and the map made with another. *)
    let put, added, same =
      match held with
      | Some (x, copy) -> ((fun i -> p "%s; %s" (set_at r a i v) x), copy added, x)
      | None -> (put, added, a)
    in
    match gen env index with
    | ic, RSmall when known_inside a index ->
        p "(let %s = %s in let %s = %s in let %s = %s in %s)" a c n ic v value (put n)
    | ic, RSmall ->
        p
          "(let %s = %s in let %s = %s in if %s >= 0 && %s <= %s then (let %s = %s in \
           if %s < %s then (%s) else %s) else %s)"
          a c n ic n n length v value n length (put n) added same
    | ic, h ->
        let i = name "i" in
        p
          "(let %s = %s in let %s = %s in let %s = z_index %s (%s) in if %s >= 0 || \
           Z.equal %s (Z.of_int (%s)) then (let %s = %s in if %s >= 0 then (%s) else %s) \
           else %s)"
          a c n (coerce h RInt ic) i n length i n length v value i (put i) added same
  and lambda env l =
    let names = List.map (fun (b : binding) -> b.name) l.params in
    let env = List.map (fun n -> (n, (local n, RValue))) names @ env in
    p "(function [ %s ] -> %s | _ -> Rt.internal \"wrong number of arguments\")"
      (String.concat "; " (List.map local names))
      (want env RValue l.body)
  (* Whether a clause of a match on types takes the value, whose type is [its]. *)
  and taken env (_, takes) =
    asks_types := true;
    p "Types.fit ~shape its %s <> None" (type_code env takes)
  (* A pattern on a typed scrutinee: its OCaml pattern, guards and names, or
     None for one only a Value.t can take. *)
  and typed_pattern h (pat : pattern) =
    let guards = ref [] and binds = ref [] in
    let rec go h (pat : pattern) =
      match (pat.pat, h) with
      | PWild, _ -> Some "_"
      | PVar n, _ when pat.takes = None ->
          binds := (n, h) :: !binds;
          Some (local n)
      | PInt n, RInt ->
          let v = name "n" in
          guards := p "Z.equal %s %s" v (z n) :: !guards;
          Some v
      | PInt n, RFloat -> go h { pat with pat = PFloat (Z.to_float n) }
      | PInt n, RSmall when Z.fits_int n -> Some (p "(%s)" (Z.to_string n))
      | PInt n, RFixed f ->
          let low, high = Num.range f in
          if Z.leq low n && Z.leq n high then Some (p "(%s)" (Z.to_string n))
          else (
            guards := "false" :: !guards;
            Some "_")
      | PFloat f, RFloat ->
          let v = name "x" in
          guards := p "%s = (%h)" v f :: !guards;
          Some v
      | PCtor (c, ps), RVariant i -> (
          match List.assoc_opt c (Dynarray.get variant_ctors i) with
          | Some fields when List.length fields = List.length ps ->
              let each = List.map2 go fields ps in
              if List.mem None each then None
              else Some (construct i c (List.map Option.get each))
          | _ -> None)
      | PStr s, RStr -> Some (p "%S" s)
      | PBool b, RBool -> Some (p "%b" b)
      | PVector ps, RArray r when r <> RByte ->
          let each = List.map (go r) ps in
          if List.mem None each then None
          else Some (p "[| %s |]" (String.concat "; " (List.map Option.get each)))
      | _ -> None
    in
    Option.map (fun pattern -> (pattern, !guards, !binds)) (go h pat)
  and pattern guards (pat : pattern) =
    let each ps = String.concat "; " (List.map (pattern guards) ps) in
    match pat.pat with
    | PWild -> "_"
    | PVar n -> local n
    | PInt n ->
        let v = name "n" in
        guards := p "Value.is_whole %s %s" (z n) v :: !guards;
        v
    | PFloat f ->
        let v = name "x" in
        guards := p "%s = (%h)" v f :: !guards;
        p "Value.Float %s" v
    | PStr s -> p "Value.Str %S" s
    | PBool b -> p "Value.Bool %b" b
    | PCtor (n, ps) -> p "Value.Ctor (%S, [ %s ])" n (each ps)
    | PVector ps -> p "Value.Vector [| %s |]" (each ps)
    | PMap _ -> assert false
  in
  let say shown text = if show && shown then p "print_endline %S;\n" text else "" in
  (* What a reference holds before the program sets it. *)
  let start = function
    | RValue -> "Value.Unit"
    | RInt -> "Z.zero"
    | RSmall -> "0"
    | RFloat -> "0."
    | RBool -> "false"
    | RStr -> "\"\""
    | RUnit -> "()"
    | RFixed _ -> "0"
    | RArray RByte -> "Bytes.empty"
    | RArray _ -> "[||]"
    | RByte -> "0"
    | RRecord _ | RVariant _ | RFn _ -> "(Obj.magic 0)"
  in
  (* Functions are printed at the top, outside the program's run, where OCaml
     can inline them: a constant one reads is a reference there, set where
     the program defines it, as a cell is. Order holds, since a function is
     reached only after its own place. *)
  let constant = Hashtbl.create 64 and held = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = { kind = Fn _; _ }; _ } -> ()
      | Def { name; _ } | Native { name; ocaml = Some _; _ } ->
          Hashtbl.replace constant name.name ()
      | Ns { name; imports; _ } ->
          List.iter
            (fun (i : Ast.import) -> Hashtbl.replace constant (name ^ "/" ^ i.local) ())
            imports
      | _ -> ())
    entries;
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = { kind = Fn l; _ }; _ } ->
          List.iter
            (fun n ->
              if Hashtbl.mem constant n && not (Hashtbl.mem literals n) then
                Hashtbl.replace held n ())
            (Ast.references l.body)
      | _ -> ())
    entries;
  let tops = ref [] and early = ref [] in
  let define n code r =
    if is_cell n then p "g_%s := %s;\n" (mangle n) (coerce r (cell_rep n) code)
    else if Hashtbl.mem held n then (
      Hashtbl.replace reps n (p "!g_%s" (mangle n), r);
      tops :=
        p "let g_%s : %s ref = ref %s\n" (mangle n) (ocaml_type r) (start r) :: !tops;
      p "g_%s := %s;\n" (mangle n) code)
    else (
      Hashtbl.replace reps n (p "g_%s" (mangle n), r);
      p "let g_%s = %s in\n" (mangle n) code)
  in
  (* A native's or a constructor's Value.t, which nothing can make fail. *)
  let define_top n code =
    Hashtbl.replace reps n (p "g_%s" (mangle n), RValue);
    early := p "let g_%s = %s\n" (mangle n) code :: !early
  in
  (* A function whose calls to itself are each the last thing it does: a loop
     that changes its parameters in place, so OCaml boxes no Float it passes
     on. A call to itself sets them for the next turn; any other end gives
     the result and stops. [call]: printed where it is called instead, with
     the arguments of that call; [fills]: with the variables of the caller's
     record its parameter j takes as its own, where each end leaves what it
     gives. *)
  let one_domain = not parts in
  let rec looping ?call ?fills ~f fname (l : lambda) (ps, r) =
    let refs = List.map (fun _ -> name "p") ps in
    let again = name "again" and out = name "out" and stopped = ref false in
    (* A parameter every call to itself passes on as it is stays the one the
       function was given: a Float it passes to another function goes as it
       came, boxed once by its caller. *)
    let rec ends (e : expr) =
      match e.kind with
      | If { then_branch; else_branch; _ } -> ends then_branch @ ends else_branch
      | Let { bindings = [ (_, { kind = Fn _; _ }) ]; how = Recursive; _ } -> []
      | Let { body; _ } -> ends body
      | Call { func = { kind = Var n; _ }; args } when n = fname -> [ args ]
      | _ -> []
    in
    let kept =
      List.mapi
        (fun i (b : binding) ->
          (not (Rewrite.rebinds b.name l.body))
          && List.for_all (fun xs -> Rewrite.is_var b.name (List.nth xs i)) (ends l.body))
        l.params
    in
    (* Where it is called, each argument is named first, in order, but for a
       record held as a variable for each field. *)
    let sources, named =
      match call with
      | None -> (List.map (fun (b : binding) -> local b.name) l.params, "")
      | Some (env, args) ->
          let each i (q, a) =
            match fills with
            | Some (j, _) when i = j -> ("", "")
            | _ when fielded env a -> (want env q a, "")
            | _ ->
                let x = name "a" in
                (x, p "let %s = %s in " x (want env q a))
          in
          let xs = List.mapi each (List.combine ps args) in
          (List.map fst xs, String.concat "" (List.map snd xs))
    in
    (* A record parameter only read by key, given back, or passed back as one
       written out is a variable for each field and one for its order, read
       where it is used: no record is made for a turn. *)
    let parts =
      List.mapi
        (fun i ((b : binding), r) ->
          match (fills, r) with
          | Some (j, fields), _ when i = j -> Some fields
          | _, RRecord ri when passed_back ~into:refills fname i b.name l.body ->
              let var (k, _) = (k, name "p") in
              Some (ri, name "p", List.map var (Dynarray.get record_fields ri))
          | _ -> None)
        (List.combine l.params ps)
    in
    let given =
      List.map2
        (fun ((b : binding), r) (source, (kept, part)) ->
          match part with
          | None -> (b.name, ((if kept then source else local b.name), r))
          | Some ((_, _, vars) as fields) ->
              let code = itself fields in
              Hashtbl.replace scalars code (List.map (fun (k, x) -> (k, "!" ^ x)) vars);
              (b.name, (code, r)))
        (List.combine l.params ps)
        (List.combine sources (List.combine kept parts))
    in
    given_lengths fname l (List.map (fun (_, (c, _)) -> c) given) @@ fun () ->
    (* At a call to itself, [fields] sets those of a record parameter from what
       it passes back. *)
    let rec tail ?fields env (e : expr) =
      match e.kind with
      | If { condition; then_branch; else_branch } ->
          p "(if %s then %s else %s)" (test env condition) (tail ?fields env then_branch)
            (tail ?fields env else_branch)
      | Let { bindings = [ (_, { kind = Fn _; _ }) ]; how = Recursive; _ } -> last env e
      | Let { bindings; body; _ } ->
          let rec chain env = function
            | [] -> tail ?fields env body
            | (b, v) :: rest ->
                let c, h = gen env v in
                p "(let %s = %s in %s)" (local b.name) c
                  (chain ((b.name, (local b.name, h)) :: env) rest)
          in
          chain env bindings
      | _ when fields <> None -> fill (Option.get fields) env e
      | Call { func = { kind = Var n; _ } as func; args }
        when n = fname && not (List.mem_assoc n env) -> (
          let callee =
            match copy_of func n (Some args) with
            | Some (c, _, RFn (qs, _)) -> Some (c, qs)
            | _ -> (
                match Hashtbl.find_opt reps n with
                | Some (c, RFn (qs, _)) -> Some (c, qs)
                | _ -> None)
          in
          (* A parameter passed on as it is stays as it is. *)
          let same (b : binding) (a : expr) =
            match (a.kind, List.assoc_opt b.name env, List.assoc_opt b.name given) with
            | Var n, Some x, Some y -> n = b.name && x == y
            | _ -> false
          in
          let set (((x, b), part), (q, a)) =
            match part with
            | _ when same b a -> None
            | Some fields -> Some (tail ~fields env a)
            | None -> Some (p "%s := %s" x (want env q a))
          in
          match callee with
          | Some (c, qs) when c = f && qs = ps ->
              let sets =
                List.filter_map set
                  (List.combine
                     (List.combine (List.combine refs l.params) parts)
                     (List.combine qs args))
              in
              p "(%s)" (if sets = [] then "()" else String.concat "; " sets)
          | _ -> last env e)
      | _ -> last env e
    (* [e] into the variables of a record kept as [fields]: written out, every
       field worked out before any is set, as each reads the old ones; itself,
       nothing; a loop called only here, printed here with them as its own. *)
    and fill ((ri, o, vars) as fields) env (e : expr) =
      let mine (a : expr) =
        match a.kind with
        | Var n -> Option.map fst (List.assoc_opt n env) = Some (itself fields)
        | _ -> false
      in
      match e.kind with
      | Record fs ->
          let values = List.map (fun (k, v) -> (k, name "t", v)) fs in
          let value (k, t, v) = p "let %s = %s in " t (want env (field_rep ri k) v) in
          let set (k, t, _) = p "; %s := %s" (List.assoc k vars) t in
          p "(%s%s := %s%s)" (String.concat "" (List.map value values)) o
            (order ri (List.map fst fs)) (String.concat "" (List.map set values))
      | _ when mine e -> "()"
      | Call { func = { kind = Var g; _ }; args }
        when Hashtbl.mem once g && not (List.mem_assoc g env) -> (
          match (Rewrite.only_one mine args, Hashtbl.find_opt reps g) with
          | Some j, Some (gf, RFn (gps, gr))
            when gr = RRecord ri && List.nth gps j = gr
                 && List.length gps = List.length args ->
              looping ~call:(env, args) ~fills:(j, fields) ~f:gf g (Hashtbl.find once g)
                (gps, gr)
          | _ -> whole fields env e)
      | _ -> whole fields env e
    and whole (ri, o, vars) env e =
      let t = name "t" in
      let set (k, x) = p "; %s := %s" x (read ri k t) in
      p "(let %s = %s in %s := (%s).r%d'%s)" t (want env (RRecord ri) e) o t ri
        (String.concat "" (List.map set vars))
    and last env e =
      stopped := true;
      match fills with
      | Some (_, fields) -> p "(%s; %s := false)" (fill fields env e) again
      | None -> p "(%s := %s; %s := false)" out (want env r e) again
    in
    let start x source = function
      | None -> p "let %s = ref %s in " x source
      | Some (ri, o, vars) ->
          let field (k, x) = p "let %s = ref %s in " x (read ri k source) in
          p "let %s = ref (%s).r%d' in %s" o source ri
            (String.concat "" (List.map field vars))
    in
    let turn x (b : binding) = function
      | None -> p "let %s = !%s in " (local b.name) x
      | Some _ -> ""
    in
    (* The caller's record has its variables already. *)
    let each f =
      String.concat ""
        (List.mapi
           (fun i ((x, b), (source, (kept, part))) ->
             match fills with
             | _ when kept -> ""
             | Some (j, _) when i = j -> ""
             | _ -> f x b source part)
           (List.combine (List.combine refs l.params)
              (List.combine sources (List.combine kept parts))))
    in
    let unset =
      match r with
      | RFloat -> "0."
      | RSmall | RFixed _ | RByte -> "0"
      | RBool -> "false"
      | RStr -> "\"\""
      | RUnit -> "()"
      | _ -> "(unset ())"
    in
    (* Where one domain runs the program, the vector a loop's turns lend is
       kept for its next start, as allocating it is a call into C; a start
       inside one that uses it, through a call, makes its own. *)
    let bufs, freed =
      List.split
        (List.map
           (fun v ->
             let buf = name "buf" in
             Ranges.Nodes.replace lending v buf;
             if not one_domain then (p "let %s = ref [||] in " buf, "")
             else
               let lent = name "lent" and busy = name "busy" and own = name "own" in
               early :=
                 p "let %s : %s ref = ref [||] and %s = ref false\n" lent
                   (ocaml_type (rep_e v)) busy
                 :: !early;
               ( p "let %s = not !%s in let %s = if %s then (%s := true; %s) else \
                    ref [||] in "
                   own busy buf own busy lent,
                 p "if %s then %s := false; " own busy ))
           (turns fname l.body))
    in
    (* The length of a vector it passes on as it is, worked out once. *)
    let once =
      List.concat
        (List.map2
           (fun q (source, kept) ->
             match q with
             | RArray r when kept && not (Hashtbl.mem lengths source) ->
                 let n = name "len" in
                 let code = p "let %s = %s in " n (length_of r source) in
                 Hashtbl.add lengths source n;
                 [ (source, code) ]
             | _ -> [])
           ps (List.combine sources kept))
    in
    (* What every turn works out the same from the parameters it passes on as
       they are is worked out once, before the first: OCaml moves nothing out
       of a loop. *)
    let fixed =
      List.filter_map
        (fun ((b : binding), kept) -> if kept then Some b.name else None)
        (List.combine l.params kept)
    in
    let lifted, _ =
      List.fold_left
        (fun (lifted, env) (v, bound) ->
          let c, r = gen env v and x = name "fixed" in
          let env = match bound with Some n -> (n, (x, r)) :: env | None -> env in
          (lifted @ [ (v, x, r, c) ], env))
        ([], given) (fixed_parts fixed l.body)
    in
    List.iter (fun (v, x, r, _) -> Ranges.Nodes.replace before_loop v (x, r)) lifted;
    (* A turn that first asks whether to stop, at an end that calls nothing,
       asks it as the while's test: no flag set at one turn and read at the
       next. The end is worked out after, from the last turn's values. *)
    let body, stop =
      match l.body.kind with
      | If { condition; then_branch; else_branch }
        when (ends then_branch = []) <> (ends else_branch = []) -> (
          let first = ends then_branch = [] in
          let go_on, stop =
            if first then (else_branch, then_branch) else (then_branch, else_branch)
          in
          let test = want given RBool condition in
          let go = tail given go_on in
          let branches s g =
            if first then p "(if %s then %s else %s)" test s g
            else p "(if %s then %s else %s)" test g s
          in
          match fills with
          | _ when !stopped -> (branches (last given stop) go, None)
          | Some (_, fields) -> (go, Some (test, first, fill fields given stop))
          | None -> (go, Some (test, first, want given r stop)))
      | _ -> (tail given l.body, None)
    in
    List.iter (fun (source, _) -> Hashtbl.remove lengths source) once;
    List.iter (fun (v, _, _, _) -> Ranges.Nodes.remove before_loop v) lifted;
    let once =
      String.concat "" (List.map snd once)
      ^ String.concat "" (List.map (fun (_, x, _, c) -> p "let %s = %s in " x c) lifted)
    in
    let starts = each (fun x _ source part -> start x source part)
    and turns = each (fun x b _ part -> turn x b part) in
    let lent loop =
      if bufs = [] then loop
      else
        let v = name "v" in
        p "(%slet %s = %s in %s%s)" (String.concat "" bufs) v loop
          (String.concat "" freed) v
    in
    lent
    @@
    match (fills, stop) with
    | _, Some (test, first, last) ->
        p "(%s%s%swhile (%s%s) do %s%s done; (%s%s))" named once starts turns
          (if first then p "not (%s)" test else test)
          turns body turns last
    | Some _, None ->
        p "(%s%s%slet %s = ref true in while !%s do %s%s done)" named once starts again
          again turns body
    | None, None ->
        p "(%s%s%slet %s = ref true in let %s = ref %s in while !%s do %s%s done; !%s)"
          named once starts again out unset again turns body out
  in
  (* One not a loop, printed where it is called with [given]'s names for its
     parameters, as [typed_function] prints its body. *)
  let at_call env (e : expr) =
    let g, l, ps, r = Option.get (callee e) in
    let args = match e.kind with Call { args; _ } -> args | _ -> assert false in
    let named, env = given env g l ps args in
    let rooted = root_of g r and old = name "old" and was = !root in
    let codes = List.map (fun (b : binding) -> fst (List.assoc b.name env)) l.params in
    let body =
      given_lengths g l codes @@ fun () ->
      root := Option.map (fun (i, _) -> (g, i, old)) rooted;
      printing := g :: !printing;
      let body = want env r l.body in
      printing := List.tl !printing;
      root := was;
      body
    in
    (p "(%s%s)" named (marked g (take_old rooted old r body)), r)
  in
  (written_out :=
     fun env g args e ->
       match Hashtbl.find_opt reps g with
       | Some (f, RFn (ps, r)) when loops g ->
           (looping ~call:(env, args) ~f g (Hashtbl.find once g) (ps, r), r)
       | _ -> at_call env e);
  (* The functions a loop calls: each call is a turn's. *)
  let in_loops = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name = { name = n; _ }; value = { kind = Fn l; _ }; _ }
        when List.mem n (Ast.references l.body)
             && last_only n (List.length l.params) l.body ->
          List.iter (fun m -> Hashtbl.replace in_loops m ()) (Ast.references l.body)
      | _ -> ())
    entries;
  (* A function defined once: [f] at its OCaml types, called directly, and [g]
     its Value.t, for the runtime. *)
  let typed_function ~f ~g fname (l : lambda) (ps, r) =
    let env =
      List.map2 (fun (b : binding) r -> (b.name, (local b.name, r))) l.params ps
    in
    let args =
      List.mapi
        (fun j ((b : binding), r) ->
          let n = given_length fname l j in
          let n = Option.fold n ~none:"" ~some:(p " (* length %d *)") in
          p "(%s : %s%s)" (local b.name) (ocaml_type r) n)
        (List.combine l.params ps)
    in
    let xs = List.map (fun _ -> name "a") ps in
    let called = Ast.references l.body in
    let self = List.mem fname called in
    (* One that takes or gives a Float OCaml writes out where it is called,
       keeping its Floats unboxed, as [@inline] does in OCaml written by hand:
       one that calls of the program's functions only those written out so, of
       at most 3000 nodes with them written out in it, not counting a half past
       2^31 (below). *)
    let ours n = match Hashtbl.find_opt how n with Some (Direct _) -> true | _ -> false in
    let rec calls (e : expr) =
      match e.kind with
      | Call { func = { kind = Var n; _ }; args } when ours n ->
          Hashtbl.find_opt inlined n :: List.concat_map calls args
      | Var n when ours n -> [ None ]
      | _ -> List.concat_map calls (Ast.children e)
    in
    let own =
      match l.body.kind with
      | If { condition = c; then_branch = t; _ } when within_test c <> None ->
          Rewrite.size c + Rewrite.size t
      | _ -> Rewrite.size l.body
    in
    let written =
      List.fold_left (fun s k -> Option.bind s (fun s -> Option.map (( + ) s) k))
        (Some own) (calls l.body)
    in
    (* So does one called from one place only: nothing is written twice. So
       does one a loop calls at each turn, Floats or none, that calls only those
       written out: the loop keeps what it holds in registers across it. So
       does a small one that takes or gives a map of Floats only: written out,
       the maps it is given and gives back can be its caller's variables
       (below). Up to 3000 nodes, builds took 40% longer and ran no faster. *)
    let once = Rewrite.called_once uses fname l in
    let within k = Option.fold ~none:false ~some:(fun n -> n <= k) written in
    let floats = function RFloat -> true | RRecord i -> all_floats i | _ -> false in
    let inline =
      (List.mem RFloat (r :: ps) && (once || within 3000))
      || (List.exists floats (r :: ps) && within 500)
      || (once && Hashtbl.mem in_loops fname && written <> None)
    in
    if inline then Option.iter (Hashtbl.replace inlined fname) written;
    let loops = self && last_only fname (List.length ps) l.body in
    let rooted = root_of fname r in
    let old = name "old" in
    let taken body = take_old rooted old r body in
    let wide, body =
      given_lengths fname l (List.map (fun (b : binding) -> local b.name) l.params)
      @@ fun () ->
      match l.body.kind with
      | _ when loops -> ("", looping ~f fname l (ps, r))
      (* Written out where it is called, a body written twice for the sizes of
         its Floats keeps the half past 2^31 in a function of its own: each
         call holds only the half that runs. *)
      | If { condition; then_branch; else_branch }
        when inline && ps <> [] && within_test condition <> None ->
          let xs = List.map (fun (b : binding) -> local b.name) l.params in
          ( p "let %s' %s : %s = %s\n" f (params args) (ocaml_type r)
              (want env r else_branch),
            p "(if %s then %s else %s' %s)"
              (within_code (want env) (Option.get (within_test condition)))
              (want env r then_branch) f (String.concat " " xs) )
      | _ ->
          root := Option.map (fun (i, _) -> (fname, i, old)) rooted;
          let body = want env r l.body in
          root := None;
          ("", taken body)
    in
    (* A loop that no longer calls itself is not recursive, so OCaml can write
       it out too. *)
    let calls_itself () =
      let named = Str.regexp (Str.quote f ^ "[^A-Za-z0-9_']") in
      try Str.search_forward named body 0 >= 0 with Not_found -> false
    in
    let self = self && ((not loops) || calls_itself ()) in
    let body = marked fname body in
    (* One that calls itself is defined with its Value.t, which it may pass on. *)
    p "%slet%s %s%s %s : %s = %s\n%s " wide
      (if inline then "[@inline]" else "")
      (if self then "rec " else "")
      f (params args) (ocaml_type r) body
      (if self then "and" else "let")
    ^ p
        "%s = Value.Builtin { builtin_name = %S; run = (function [ %s ] -> %s | _ -> \
         Rt.internal \"wrong number of arguments\") }\n"
        g (unversioned fname) (String.concat "; " xs)
        (box r (call f (List.map2 unbox ps xs)))
  in
  (* A generic function's original, told its number types as it runs: what
     reaches it at types no use fixes. *)
  let told_function name (l : lambda) told value =
    let names = List.map (fun (b : binding) -> b.name) l.params in
    let env = List.map (fun n -> (n, (local n, RValue))) names in
    let env = telling value env in
    let ps =
      String.concat " " (told @ if names = [] then [ "()" ] else List.map local names)
    in
    let f = direct name and g = "g_" ^ mangle name in
    p "let rec %s %s = %s\nand %s = %s\n" f ps (want env RValue l.body) g
      (generic value
         (p
            "Value.Builtin { builtin_name = %S; run = (function [ %s ] -> %s %s | _ -> \
             Rt.internal \"wrong number of arguments\") }"
            (unversioned name)
            (String.concat "; " (List.map local names))
            f ps))
  in
  (* A top-level task runs, and the lines after it wait for it to end:
     they are what is called when it ends, so each opens a parenthesis. *)
  let waits = ref 0 in
  (* The globals as each typed function's statement saw them, for its copies. *)
  let seen = Hashtbl.create 64 in
  let statement (top, outcome, shown) =
    let text = Session.outcome_to_string outcome in
    match top with
    | Def { name; value = { kind = Run task; _ }; _ } ->
        incr waits;
        ( "",
          p "Rt.now %s (fun v ->\n%s" (want [] RValue task) (define name.name "v" RValue)
          ^ say shown text )
    | (Def { name; _ } | Native { name; _ }) when not (used name.name) ->
        ("", say shown text)
    | Def { name; value = { kind = Fn l; typed = Generic (vars, _); _ } as value; _ }
      when not (is_cell name.name) ->
        (told_function name.name l (List.map told vars) value, say shown text)
    | Def { name; value = { kind = Fn l; _ } as value; _ } when not (is_cell name.name) ->
        let sig_ = signature ~name:name.name value l in
        let f = direct name.name and g = "g_" ^ mangle name.name in
        Hashtbl.replace reps name.name (f, RFn (fst sig_, snd sig_));
        Hashtbl.replace values name.name g;
        writing := name.name;
        let code = typed_function ~f ~g name.name l sig_ in
        writing := "";
        Hashtbl.replace seen name.name (Hashtbl.copy reps);
        let fill =
          if Hashtbl.mem forward name.name then p "c_%s := %s;\n" (mangle name.name) f
          else ""
        in
        (code, fill ^ say shown text)
    | Def { name; value; _ } ->
        let code, r =
          match value.kind with
          | Fn l ->
              (* Inside its body the function's own name is itself, as in the
                 interpreter. *)
              let env = [ (name.name, (local name.name, RValue)) ] in
              ( generic value
                  (p "(let rec %s = Value.Builtin { builtin_name = %S; run = %s } in %s)"
                     (local name.name) (unversioned name.name)
                     (lambda (telling value env) l)
                     (local name.name)),
                RValue )
          | _ -> gen [] value
        in
        ("", define name.name code r ^ say shown text)
    (* A program's own native: the OCaml value, called directly, so OCaml's
       compiler checks the type the program gives it. *)
    | Native { name; ty; ocaml = Some (path, _); _ } -> (
        let rec rep : Ocaml_calls.kind -> rep = function
          | Float -> RFloat
          | Int -> RInt
          | Str -> RStr
          | Bool -> RBool
          | Unit -> RUnit
          | Vector k -> RArray (rep k)
        in
        let rec into (k : Ocaml_calls.kind) code =
          match k with
          | Int -> p "(Rt.to_ocaml_int %s)" code
          | Vector k when into k "x" <> "x" ->
              p "(Array.map (fun x -> %s) %s)" (into k "x") code
          | _ -> code
        and out (k : Ocaml_calls.kind) code =
          match k with
          | Int -> p "(Z.of_int %s)" code
          | Vector k when out k "x" <> "x" ->
              p "(Array.map (fun x -> %s) %s)" (out k "x") code
          | _ -> code
        in
        match Ocaml_calls.signature ty with
        | None -> raise (Unsupported ("an OCaml value of this type", name.name_span))
        | Some (_, r, false) ->
            ("", define name.name (out r path) (rep r) ^ say shown text)
        | Some ((ps, r, true) as signature) ->
            let f = direct name.name and g = "g_" ^ mangle name.name in
            let args = List.mapi (fun i k -> (p "a%d" i, k)) ps in
            let typed =
              List.map (fun (a, k) -> p "(%s : %s)" a (ocaml_type (rep k))) args
            in
            let call =
              p "((%s) %s)" path (params (List.map (fun (a, k) -> into k a) args))
            in
            Hashtbl.replace reps name.name (f, RFn (List.map rep ps, rep r));
            Hashtbl.replace values name.name g;
            ( p "let %s %s : %s = %s\nlet %s = %s\n" f (params typed)
                (ocaml_type (rep r))
                (out r (p "(try %s with e -> Rt.ocaml_raised %S e)" call path))
                g (Ocaml_calls.value name.name path signature),
              say shown text ))
    | Native { name; _ } ->
        define_top name.name
          (p "(List.assoc %S (Builtins.all @ !Builtins.extra))" name.name);
        ("", say shown text)
    | Type { ctors; _ } ->
        let made (c : Ast.ctor) =
          define_top c.ctor_name
            (if c.fields = [] then p "(Value.Ctor (%S, []))" c.ctor_name
             else p "(Rt.constructor %S)" c.ctor_name);
          Option.fold c.word ~none:"" ~some:(fun w ->
              p "Hashtbl.replace Value.words %S %S;\n" c.ctor_name w)
        in
        ("", String.concat "" (List.map made ctors) ^ say shown text)
    | Expr e ->
        let ty = match outcome with Session.Evaluated { ty; _ } -> ty | _ -> "" in
        let acts = Ast.acts e in
        let e, runs = match e.kind with Run task -> (task, true) | _ -> (e, false) in
        if shown || runs then incr waits;
        if shown then
          ("", p "Rt.top ~runs:%b %s %S (fun () ->\n" runs (want [] RValue e) ty)
        else if runs then ("", p "Rt.now %s (fun _ ->\n" (want [] RValue e))
        else if acts then ("", p "ignore %s;\n" (want [] RValue e))
        else ("", "")
    (* Handlers and views go to the runtime as they come. *)
    | On { handler; window; _ } ->
        ( "",
          p
          "Value.handlers := !Value.handlers @ [ { Value.from = None; window = %b; \
           handle = %s } ];\n"
          window (want [] RValue handler)
          ^ say shown text )
    | View { place; draw; _ } ->
        (* A window's pixels go to it as they are, not boxed one by one. *)
        let draw =
          match rep_e draw with
          | RFn ([], RArray (RFixed U32)) as r ->
              p "(let f = %s in Value.Builtin { builtin_name = \"\"; \
                 run = (fun _ -> Value.Opaque (Rt.Pixels (Rt.draw f))) })"
                (want [] r draw)
          | _ -> want [] RValue draw
        in
        ( "",
          p
          "Value.views := !Value.views @ [ { Value.at = None; place = %s; draw = %s } \
           ];\n"
          (want [] RValue place) draw
          ^ say shown text )
    | Ns _ | Macro _ -> ("", say shown text)
  in
  let references =
    List.filter_map
      (fun (top, _, _) ->
        match top with
        | Def { name; value = { kind = Fn l; _ } as value; _ }
          when Hashtbl.mem forward name.name && used name.name ->
            let ps, r = signature ~name:name.name value l in
            let n = mangle name.name in
            Hashtbl.replace reps name.name (p "!c_%s" n, RFn (ps, r));
            let unset = if ps = [] then [ "()" ] else List.map (fun _ -> "_") ps in
            Some
              (p "let c_%s : %s ref = ref (fun %s -> Rt.internal %S)\n" n
                 (ocaml_type (RFn (ps, r)))
                 (String.concat " " unset)
                 (name.name ^ " is used before its definition"))
        | _ -> None)
      entries
  in
  let statements = List.map statement entries in
  (* A copy can ask for copies of other functions, defined before it. It
     reaches the globals as its original did, where it is: one defined later,
     through its forward reference. *)
  let made = Hashtbl.create 16 in
  while not (Queue.is_empty wanted) do
    let n, i, l, sig_ = Queue.pop wanted in
    let now = Hashtbl.copy reps in
    Option.iter
      (fun was ->
        Hashtbl.reset reps;
        Hashtbl.iter (Hashtbl.replace reps) was)
      (Hashtbl.find_opt seen n);
    Hashtbl.add made n
      (typed_function ~f:(p "f%d_%s" i (mangle n)) ~g:(p "g%d_%s" i (mangle n)) n l sig_);
    Hashtbl.reset reps;
    Hashtbl.iter (Hashtbl.replace reps) now
  done;
  (* Each function's copies come right after it, before anything uses them. *)
  let statements =
    List.map2
      (fun (top, _, _) (code, inside) ->
        match top with
        | Def { name; _ } ->
            (code ^ String.concat "" (List.rev (Hashtbl.find_all made name.name)), inside)
        | _ -> (code, inside))
      entries statements
  in
  let cells =
    Hashtbl.fold
      (fun n h acc ->
        if h = Cell && is_cell n && used n then
          let r = cell_rep n in
          p "let g_%s : %s ref = ref %s\n" (mangle n) (ocaml_type r) (start r) :: acc
        else acc)
      how []
  in
  (* The record types, and how each becomes a Value.t and back. *)
  let declarations =
    let count = Dynarray.length record_fields
    and variants = Dynarray.length variant_ctors in
    let variant i =
      let ctors = Dynarray.get variant_ctors i in
      let decl (c, fields) =
        if fields = [] then constructor i c
        else
          p "%s of %s" (constructor i c)
            (String.concat " * " (List.map ocaml_type fields))
      in
      let xs fields = List.mapi (fun k _ -> p "x%d" k) fields in
      let boxed (c, fields) =
        p "%s -> Value.Ctor (%S, [ %s ])"
          (construct i c (xs fields))
          c
          (String.concat "; " (List.map2 box fields (xs fields)))
      and unboxed (c, fields) =
        p "Value.Ctor (%S, [ %s ]) -> %s" c
          (String.concat "; " (xs fields))
          (construct i c (List.map2 unbox fields (xs fields)))
      in
      ( p "v%d = %s" i (String.concat " | " (List.map decl ctors)),
        p
          "box_v%d = function %s\n\
           and unbox_v%d = function %s | _ -> Rt.internal \"expected a constructor\""
          i
          (String.concat " | " (List.map boxed ctors))
          i
          (String.concat " | " (List.map unboxed ctors)) )
    in
    let variants = List.init variants variant in
    if count = 0 && variants = [] then ""
    else
      let decl i =
        let fs = Dynarray.get record_fields i in
        let typed fs =
          let mut = if Hashtbl.mem refilled i then "mutable " else "" in
          List.map
            (fun (k, r) ->
              let n = Option.fold (long i k) ~none:"" ~some:(p " (* length %d *)") in
              p "%s%s : %s%s" mut (field i k) (ocaml_type r) n)
            fs
        in
        let near, far = List.partition (fun (k, _) -> not (apart i k)) fs in
        let floats = if far = [] then [] else [ p "r%d'f : r%df" i i ] in
        p "r%d = { r%d' : %s; %s }%s" i i
          (if all_floats i then "float" else "int")
          (String.concat "; " (typed near @ floats))
          (if far = [] then ""
           else p "\nand r%df = { %s }" i (String.concat "; " (typed far)))
      in
      let convert i =
        let fs = Dynarray.get record_fields i in
        let o = if all_floats i then p "(int_of_float r.r%d')" i else p "r.r%d'" i in
        p
          "box_r%d (r : r%d) = Rt.record %s [ %s ]\n\
           and unbox_r%d v = let o, fs = Rt.fields v in %s"
          i i o
          (String.concat "; "
             (List.map (fun (k, r) -> p "(%S, %s)" k (box r (read i k "r"))) fs))
          i
          (built i
             (if all_floats i then "float o" else "o")
             (List.map (fun (k, r) -> (k, unbox r (p "(List.assoc %S fs)" k))) fs))
      in
      "type "
      ^ String.concat "\nand " (List.init count decl @ List.map fst variants)
      ^ "\n\nlet rec "
      ^ String.concat "\nand " (List.init count convert @ List.map snd variants)
      ^ "\n\n"
  in
  let order_lines =
    Hashtbl.fold
      (fun keys o acc ->
        p "let %s = Rt.order [ %s ]\nlet %sf = float %s\n" o
          (String.concat "; " (List.map (p "%S") keys))
          o o
        :: acc)
      orders []
  in
  "[@@@warning \"-a\"]\nopen Vastra\n\n" ^ small_ints
  ^ (if !asks_types then shapes !Rewrite.env.types else "")
  ^ (if parts then "" else one_cell)
  ^ (if Ranges.Nodes.length bounds > 0 then int_bounds else "")
  ^ p "let () = Rt.places %d\nlet () = Rt.draws %d\n" !places !draws
  ^ declarations
  ^ String.concat "" order_lines
  ^ (if window then "let () = Vastra_window.install ()\n" else "")
  ^ (if desktop then "let () = Vastra_desktop.install ()\n" else "")
  ^ String.concat "" (List.rev !early)
  ^ String.concat "" cells
  ^ String.concat "" references
  ^ String.concat "" (List.rev !tops)
  ^ String.concat "" (List.map fst statements)
  ^ "\nlet () =\n"
  ^ "  Rt.show_mode := " ^ string_of_bool show ^ ";\n"
  ^ p "  Rt.names := [ %s ];\n"
      (String.concat "; " (List.map (fun (n, m) -> p "(%S, %S)" n m) names))
  ^ "  Rt.main (fun () ->\n"
  ^ String.concat "" (List.map snd statements)
  (* What it sent is handled, and a window it opened runs its frames. *)
  ^ "Value.handle_sent ();\n!Value.loop ();\nRt.finish ()"
  ^ String.make !waits ')' ^ ")\n"

(* Checks the program in [path] like `vastra run` does, and gives its OCaml source,
   the libraries it links with (a window's links SDL, a desktop's ctypes) and
   where it copies a vector or a map. *)
let program ~show path source =
  (* Like `vastra FILE` when showing results, like `vastra run` otherwise. *)
  match Session.check_program ~platform:"native" ~run_tasks:(not show) path source with
  | Error d -> Error d
  | Ok s -> (
      (* Results show names as typed in the program's file. *)
      let names =
        let env = s.state.env in
        let keys m = List.map fst (Infer.Env.bindings m) in
        List.filter_map
          (fun n ->
            let m = Infer.shown env n in
            if m <> n then Some (n, m) else None)
          (keys env.ctors @ keys env.vars)
      in
      let window = List.mem "vastra.window" s.state.loaded in
      let desktop = List.mem "vastra.desktop" s.state.loaded in
      let entries = List.rev (Option.value s.trace ~default:[]) in
      let packages =
        List.concat_map
          (fun (top, _, _) ->
            match top with Native { ocaml = Some (_, ps); _ } -> ps | _ -> [])
          entries
      in
      let library =
        String.concat ","
          (("vastra" :: (if window then [ "vastra.window" ] else []))
          @ (if desktop then [ "vastra.desktop" ] else [])
          @ List.sort_uniq compare packages)
      in
      let worked = Hashtbl.find_opt s.worked in
      match generate ~show ~window ~desktop ~names ~env:s.state.env ~worked entries with
      | code -> Ok (code, library, Session.copy_list s)
      | exception Unsupported (what, span) ->
          Error
            (Diagnostic.make ~why:"build" Syntax span
               (what ^ " is not supported by vastra build yet")
            |> Diagnostic.note "run the program with `vastra run` instead"))
