(* What a number may be, found before printing, which both printers read: an Int
   that stays a safe integer needs no BigInt in JavaScript, and is an OCaml int
   natively; a clamp needs no test it cannot fail. *)

open Ast
open Rewrite

(* What a number may be, as far as the printer can tell: between lo and hi, or
   NaN where nan says so. An Int is never NaN. *)
type range = { lo : float; hi : float; nan : bool }

let any = { lo = Float.neg_infinity; hi = Float.infinity; nan = true }
let exact x = if Float.is_nan x then any else { lo = x; hi = x; nan = false }
let within lo hi = { lo; hi; nan = false }

(* What an empty vector holds: nothing. *)
let nothing = { lo = Float.infinity; hi = Float.neg_infinity; nan = false }

let union a b =
  { lo = Float.min a.lo b.lo; hi = Float.max a.hi b.hi; nan = a.nan || b.nan }

let widened old r =
  {
    r with
    lo = (if r.lo < old.lo then Float.neg_infinity else r.lo);
    hi = (if r.hi > old.hi then Float.infinity else r.hi);
  }

(* Every value is a safe integer: an Int that is a JavaScript number. *)
let safe r = (not r.nan) && r.lo >= -9007199254740991. && r.hi <= 9007199254740991.
let maybe_zero r = not (r.lo > 0. || r.hi < 0.)

(* Whether the product of two whole numbers can be -0 as a Float: 0 times one below 0. *)
let minus_zero a b =
  (maybe_zero a && b.lo < 0.) || (maybe_zero b && a.lo < 0.)

let int32 r = r.lo > -2147483648. && r.hi < 2147483648.

(* Interval arithmetic. Where infinities meet, or one meets 0, NaN may come. *)
let bounds nan xs =
  if List.exists Float.is_nan xs then any
  else
    {
      lo = List.fold_left Float.min Float.infinity xs;
      hi = List.fold_left Float.max Float.neg_infinity xs;
      nan;
    }

let negate r = { r with lo = -.r.hi; hi = -.r.lo }
let plus a b = bounds (a.nan || b.nan) [ a.lo +. b.lo; a.hi +. b.hi ]
let minus a b = plus a (negate b)

let times a b =
  bounds (a.nan || b.nan) [ a.lo *. b.lo; a.lo *. b.hi; a.hi *. b.lo; a.hi *. b.hi ]

let divide a b =
  if maybe_zero b then any
  else bounds (a.nan || b.nan) [ a.lo /. b.lo; a.lo /. b.hi; a.hi /. b.lo; a.hi /. b.hi ]

(* a and b where a < b holds (a <= b, unless strict). Found from a comparison
   that was false, NaN may be why: then nan stays, and a NaN side says nothing
   of the other. Strictly below a Float is the Float before it, so that
   (to-int x) of an x below 5.0 is at most 4. *)
let order ~strict ~int ~sure a b =
  let below x = if not strict then x else if int then x -. 1. else Float.pred x in
  let above x = if not strict then x else if int then x +. 1. else Float.succ x in
  let a' =
    if b.nan && not sure then a
    else { a with hi = Float.min a.hi (below b.hi); nan = a.nan && not sure }
  in
  let b' =
    if a.nan && not sure then b
    else { b with lo = Float.max b.lo (above a.lo); nan = b.nan && not sure }
  in
  (a', b')

let meet a b =
  { lo = Float.max a.lo b.lo; hi = Float.min a.hi b.hi; nan = a.nan && b.nan }

(* x * x, which is never below 0. *)
let square a =
  let r = times a a in
  if a.lo < 0. && a.hi > 0. then { r with lo = 0. } else r

let fixed_type t =
  match t with
  | Some (Types.Con (c, [])) when Num.is_name c -> (
      match Num.of_name c with Num.Fixed f -> Some f | _ -> None)
  | _ -> None

(* What the checker found an expression to be. *)
let type_of (e : expr) =
  match e.typed with
  | Type t -> Some t
  | Literal (Known n) | Use ([ Known n ], _) -> Some (Types.con (Num.name n))
  | _ -> None

let named t = match t with Some (Types.Con (c, _)) -> c | _ -> ""

(* A map, a function, a string: what holds no number of its own, so a key
   that holds one in some maps holds only the numbers stored under it. *)
let numberless e =
  match type_of e with
  | Some (Types.Record _ | Types.Fun _) -> true
  | t -> List.mem (named t) [ "String"; "Bool"; "Unit" ]

let short s =
  match String.rindex_opt s '/' with
  | Some i -> String.sub s (i + 1) (String.length s - i - 1)
  | None -> s

(* What a constructor holds at position i is a key of its own, as a map's is:
   every number the program makes it with. *)
let slot c i = Printf.sprintf "%s#%d" (short c) i

(* The keys that a set may add to a map: its other keys go into a map of another
   type. *)
let added entries =
  let keys = Hashtbl.create 8 in
  let step t s =
    match (t, s) with
    | Some (Types.Record row), Key (k, _) -> List.assoc_opt k (Types.fields row)
    | Some (Con (("Vector" | "Buffer"), a :: _)), At _ -> Some a
    | _ -> None
  in
  let rec look (e : expr) =
    (match e.kind with
    | Set { target; path; _ } -> (
        match (List.rev path, List.fold_left step (type_of target) path) with
        | Key (k, _) :: _, None -> Hashtbl.replace keys k ()
        | _ -> ())
    | _ -> ());
    List.iter look (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = e; _ } | Expr e | On { handler = e; _ } -> look e
      | View { place; draw; _ } ->
          look place;
          look draw
      | _ -> ())
    entries;
  keys

(* A key of a closed map type holds numbers of its own, apart from the same
   key of other types: its name, then the type's keys, but those [added]. *)
let key_of_type added k (row : Types.t) =
  let rec keys = function
    | Types.Row_extend (k, _, r) when Hashtbl.mem added k -> keys r
    | Row_extend (k, _, r) -> Option.map (List.cons k) (keys r)
    | Row_empty -> Some []
    | _ -> None
  in
  Option.map (fun ks -> k ^ " of " ^ String.concat " " (List.sort compare ks)) (keys row)

module Nodes = Hashtbl.Make (struct
  type t = expr

  let equal = ( == )
  let hash = Hashtbl.hash
end)

(* The range of every number of [entries]: [cell] tells a name the program
   changes, [plain] a value defined once. *)
let analyse ?(assumed = Hashtbl.create 64) ?(keys = Hashtbl.create 1)
    ?(lambdas = Nodes.create 1) ?(fn_params = Hashtbl.create 1)
    ?(outside = Hashtbl.create 16) ~added ~cell ~plain entries =
  let each f =
    List.iter (fun (top, _, _) ->
        match top with
        | Def { value = e; _ } | Expr e | On { handler = e; _ } -> f e
        | View { place; draw; _ } ->
            f place;
            f draw
        | _ -> ())
  in
  (* A function generic over number used at one set of types is printed at
     those alone: its numbers are that type's, a U32 one of 32 bits. *)
  let told = Hashtbl.create 16 and generic = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn _; typed = Generic ((_ :: _ as vs), _); _ }; _ }
        when not (cell name.name) ->
          Hashtbl.replace generic name.name vs
      | _ -> ())
    entries;
  let used = Hashtbl.create 16 in
  let rec walk (e : expr) =
    (match e.kind with
    | Var n when Hashtbl.mem generic n ->
        Hashtbl.add used n (match e.typed with Use (ns, _) -> Some ns | _ -> None)
    | _ -> ());
    List.iter walk (Ast.children e)
  in
  each walk entries;
  let known = function
    | Hidden v -> Hashtbl.find_opt told v
    | n -> Some (type_told n)
  in
  let rec fix () =
    let grew = ref false in
    Hashtbl.iter
      (fun n vs ->
        let itself = Some (List.map (fun v -> Hidden v) vs) in
        let others = List.filter (( <> ) itself) (Hashtbl.find_all used n) in
        let found = List.map (Option.map (List.map known)) others in
        match List.sort_uniq compare found with
        | [ Some ts ]
          when (not (Hashtbl.mem told (List.hd vs)))
               && List.length ts = List.length vs
               && List.for_all Option.is_some ts ->
            List.iter2 (fun v t -> Hashtbl.replace told v (Option.get t)) vs ts;
            grew := true
        | _ -> ())
      generic;
    if !grew then fix ()
  in
  fix ();
  let type_of (e : expr) =
    let at = function
      | Types.Var v as t -> Option.value (Hashtbl.find_opt told v) ~default:t
      | t -> t
    in
    match e.typed with
    | Literal (Hidden v) | Use ([ Hidden v ], _) -> Hashtbl.find_opt told v
    | _ -> Option.map (Types.map_type at) (type_of e)
  in
  (* The fields of maps defined at the top, as written: (get ambient :r) is 0.35. *)
  let records = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Record fs; _ }; _ } when plain name.name ->
          Hashtbl.replace records name.name fs
      | _ -> ())
    entries;
  let field env (e : expr) =
    match e.kind with
    | Get { key; record = { kind = Var n; _ } }
    | Read { target = { kind = Var n; _ }; path = [ Key (key, _) ] }
      when not (List.mem_assoc n env) ->
        Option.bind (Hashtbl.find_opt records n) (List.assoc_opt key)
    | _ -> None
  in
  (* The range of every number, found before printing, so an Int that stays a
     safe integer needs no BigInt and a clamp no test it cannot fail. A
     function's parameters take the ranges of every call to it, again and
     again until they settle; one that keeps growing grows to infinity. *)
  let ranges = Nodes.create 1024 in
  let range_of e = Option.value (Nodes.find_opt ranges e) ~default:any in
  (* What (mod a b) or (quot a b) holds in its Some, where b is never 0. *)
  let quotient (e : expr) =
    match e.kind with
    | Call { func = { kind = Var (("mod" | "quot") as op); _ }; args = [ a; b ] }
      when (range_of b).lo > 0. || (range_of b).hi < 0. ->
        let k = range_of b in
        if op = "mod" then
          Some (within 0. (Float.max (Float.abs k.lo) (Float.abs k.hi) -. 1.))
        else
          let q = divide (range_of a) k in
          let whole = if k.lo > 0. then Float.floor else Float.ceil in
          Some { q with lo = whole q.lo; hi = whole q.hi }
    | _ -> None
  in
  let fns = Hashtbl.create 64 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Fn l; _ }; _ } when not (cell name.name) ->
          Hashtbl.replace fns name.name l
      | _ -> ())
    entries;
  let seen = Hashtbl.create 64 and rounds = Hashtbl.create 64 in
  let constants = Hashtbl.create 64 in
  (* What a function gives, and what a map's key holds: every number stored
     under it. They settle round after round, as parameters do; a round reads
     the last round's and gathers its own. *)
  let gives = Hashtbl.create 64 and giving = Hashtbl.create 64 in
  let giving_lambdas = Nodes.create 64 in
  let stored = Hashtbl.create 32 and storing = Hashtbl.create 32 in
  (* A function a let names and only calls: its parameters take the ranges
     of its calls, as a top-level function's do. [locals] tells each such
     name, as the env binds it, its function. *)
  let local_assumed = Nodes.create 16 and local_seen = Nodes.create 16 in
  let locals = ref [] in
  let gather table k r =
    Hashtbl.replace table k
      (match Hashtbl.find_opt table k with Some o -> union o r | None -> r)
  in
  (* Keys a value from outside may hold, as a native gives it or a decoder
     reads it: the program's own stores are not all such a key holds. *)
  (* The program's constructors and how much each holds, by type and by name;
     an Option's and a Result's are not among them, as natives make them too. *)
  let shapes = Hashtbl.create 16 and holds = Hashtbl.create 16 in
  let arity = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Type { name; shape; ctors; _ } ->
          Hashtbl.add shapes (short name.name)
            (Option.to_list shape @ List.concat_map (fun (c : ctor) -> c.fields) ctors);
          List.iter
            (fun (c : ctor) ->
              if not (List.mem (short name.name) [ "Option"; "Result" ]) then (
                Hashtbl.add holds (short name.name) (c.ctor_name, List.length c.fields);
                Hashtbl.replace arity (short c.ctor_name) (List.length c.fields)))
            ctors
      | _ -> ())
    entries;
  let slotted c = Hashtbl.mem arity (short c) in
  let made_outside c n =
    List.iter (fun i -> Hashtbl.replace outside (slot c i) ()) (List.init n Fun.id)
  in
  let looked = Hashtbl.create 16 in
  let rec written (n : Reader.node) =
    match n.form with
    | Keyword k -> Hashtbl.replace outside k ()
    | Symbol s -> type_outside s
    | List ns | Vector ns -> List.iter written ns
    | Map kvs -> List.iter (fun (k, v) -> written k; written v) kvs
    | _ -> ()
  (* A value of this type from outside: what its fields and constructors hold
     may be anything. *)
  and type_outside s =
    if not (Hashtbl.mem looked (short s)) then (
      Hashtbl.add looked (short s) ();
      List.iter (fun (c, n) -> made_outside c n) (Hashtbl.find_all holds (short s));
      List.iter (List.iter written) (Hashtbl.find_all shapes (short s)))
  in
  let rec told (s : Shape.t) =
    match s with
    | Record fs -> List.iter (fun (k, t) -> Hashtbl.replace outside k (); told t) fs
    | Vector t | Option t | Or (t, _) | Named t -> told t
    | _ -> ()
  in
  let rec decoded (e : expr) =
    (match e.typed with Told_type s -> told s | _ -> ());
    List.iter decoded (Ast.children e)
  in
  let rec event (t : Types.t) =
    match t with Con (c, ts) -> type_outside c; List.iter event ts | _ -> ()
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Native { ty; _ } -> written ty
      (* A handler's event comes from outside. *)
      | On { handler = { typed = Type (Fun (ts, _, _)); _ } as e; _ } ->
          List.iter event ts;
          decoded e
      | Def { value = e; _ } | Expr e | On { handler = e; _ } -> decoded e
      | View { place; draw; _ } ->
          decoded place;
          decoded draw
      | _ -> ())
    entries;
  let is_int e = named (type_of e) = "Int" || fixed_type (type_of e) <> None in
  let by_type e =
    match fixed_type (type_of e) with
    | Some f ->
        let lo, hi = Num.range f in
        within (Z.to_float lo) (Z.to_float hi)
    | None -> if named (type_of e) = "Int" then { any with nan = false } else any
  in
  let called n rs =
    let rs =
      match Hashtbl.find_opt seen n with
      | Some old when List.length old = List.length rs -> List.map2 union old rs
      | _ -> rs
    in
    Hashtbl.replace seen n rs
  in
  let _, as_value = uses entries in
  (* A loop's index counted up with its counter, that starts as the counter's
     start plus some a, is the counter plus a all along: called (f … x (+ a x))
     and calling itself (f … (inc x) (inc i)), i is x + a. *)
  let derived = Hashtbl.create 8 and sites = Hashtbl.create 64 in
  let rec walk self (e : expr) =
    (match e.kind with
    | Call { func = { kind = Var n; _ }; args } -> Hashtbl.add sites n (n = self, args)
    | _ -> ());
    List.iter (walk self) (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value; _ } -> walk name.name value
      | Expr e | On { handler = e; _ } -> walk "" e
      | View { place; draw; _ } ->
          walk "" place;
          walk "" draw
      | _ -> ())
    entries;
  Hashtbl.iter
    (fun n (l : lambda) ->
      let ps = List.map (fun (b : binding) -> b.name) l.params in
      let self, outside = List.partition fst (Hashtbl.find_all sites n) in
      let counted i x (_, args) =
        match ((List.nth args i).kind, (List.nth args x).kind) with
        | ( Call { func = { kind = Var "inc"; _ }; args = [ { kind = Var a; _ } ] },
            Call { func = { kind = Var "inc"; _ }; args = [ { kind = Var b; _ } ] } )
        | Var a, Var b ->
            a = List.nth ps i && b = List.nth ps x
        | _ -> false
      in
      let start i x (_, args) =
        match ((List.nth args i).kind, (List.nth args x).kind) with
        | Call { func = { kind = Var "+"; _ }; args = [ a; b ] }, Var w
          when named (type_of a) = "Int" -> (
            match (a.kind, b.kind) with
            | Var v, _ when v = w -> Some b
            | _, Var v when v = w -> Some a
            | _ -> None)
        | _ -> None
      in
      if
        outside <> []
        && (not (Hashtbl.mem as_value n))
        && List.for_all
             (fun (_, args) -> List.length args = List.length ps)
             (self @ outside)
      then
        List.iteri
          (fun i p ->
            List.iteri
              (fun x q ->
                let starts = List.filter_map (start i x) outside in
                if
                  i <> x
                  && List.length starts = List.length outside
                  && List.for_all (counted i x) self
                  && not (rebinds p l.body || rebinds q l.body)
                then Hashtbl.add derived n (p, q, starts, ref any))
              ps)
          ps)
    fns;
  (* A function passed to one that only calls it or passes it on, to one that
     does the same: each such parameter's functions, so a call through it calls
     them with its numbers, and they are not called with anything. *)
  let callable = Hashtbl.create 8 and changed = ref true in
  Hashtbl.iter
    (fun f (l : lambda) ->
      if not (Hashtbl.mem as_value f) then
        List.iteri
          (fun i (b : binding) ->
            if not (rebinds b.name l.body) then Hashtbl.replace callable (f, i) ())
          l.params)
    fns;
  let drop k =
    if Hashtbl.mem callable k then (
      Hashtbl.remove callable k;
      changed := true)
  in
  let params_of f (l : lambda) =
    List.concat
      (List.mapi
         (fun i (b : binding) ->
           if Hashtbl.mem callable (f, i) then [ (b.name, (f, i)) ] else [])
         l.params)
  in
  let rec scan ps (e : expr) =
    match e.kind with
    | Var n -> Option.iter drop (List.assoc_opt n ps)
    | Call { func = { kind = Var n; _ }; args } when List.mem_assoc n ps ->
        List.iter (scan ps) args
    | Call { func = { kind = Var g; _ }; args } when Hashtbl.mem fns g ->
        let fits = List.length (Hashtbl.find fns g).params = List.length args in
        List.iteri
          (fun j (a : expr) ->
            match a.kind with
            | Var n when List.mem_assoc n ps ->
                if not (fits && Hashtbl.mem callable (g, j)) then drop (List.assoc n ps)
            | Var n when Hashtbl.mem fns n -> if not fits then drop (g, j)
            | Fn _ when fits -> scan ps a
            | _ ->
                drop (g, j);
                scan ps a)
          args
    | _ -> List.iter (scan ps) (Ast.children e)
  in
  let bodies go =
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name; value = { kind = Fn l; _ }; _ } when Hashtbl.mem fns name.name ->
            go (params_of name.name l) l.body
        | Def { value = e; _ } | Expr e | On { handler = e; _ } -> go [] e
        | View { place; draw; _ } ->
            go [] place;
            go [] draw
        | _ -> ())
      entries
  in
  while !changed do
    changed := false;
    bodies scan
  done;
  let flows = Hashtbl.create 8 and passed = Nodes.create 8 and through = Nodes.create 8 in
  let lambda_keys = Nodes.create 8 in
  let key (f : expr) =
    match Nodes.find_opt lambda_keys f with
    | Some k -> k
    | None ->
        let k = Printf.sprintf "#fn%d" (Nodes.length lambda_keys) in
        Nodes.replace lambda_keys f k;
        k
  in
  let targets k = Option.value (Hashtbl.find_opt flows k) ~default:[] in
  let add k t =
    if not (List.mem t (targets k)) then (
      Hashtbl.replace flows k (t :: targets k);
      changed := true)
  in
  let rec flow ps (e : expr) =
    (match e.kind with
    | Call { func = { kind = Var g; _ }; args } when Hashtbl.mem fns g ->
        List.iteri
          (fun j (a : expr) ->
            if Hashtbl.mem callable (g, j) then
              match a.kind with
              | Var n when List.mem_assoc n ps ->
                  List.iter (add (g, j)) (targets (List.assoc n ps))
              | Var n ->
                  Nodes.replace passed a ();
                  add (g, j) n
              | _ ->
                  Nodes.replace passed a ();
                  add (g, j) (key a))
          args
    | Call { func = { kind = Var n; _ }; _ } when List.mem_assoc n ps ->
        Nodes.replace through e (List.assoc n ps)
    | _ -> ());
    List.iter (flow ps) (Ast.children e)
  in
  changed := true;
  while !changed do
    changed := false;
    bodies flow
  done;
  (* The parameters a function never binds again: a call to itself that
     passes one on unchanged gives it nothing new, so it takes only the other
     calls' numbers, and a bound widened away while those grew is found again,
     even where other calls to itself change it. An Int it passes on counted
     up gives it nothing new below, and counted down nothing above. *)
  let unchanged = Hashtbl.create 16 and current = ref "" in
  Hashtbl.iter
    (fun n (l : lambda) ->
      List.iteri
        (fun i (b : binding) ->
          if not (rebinds b.name l.body) then Hashtbl.replace unchanged (n, i) b.name)
        l.params)
    fns;
  let along =
    ref []
    (* the derived indices of the function looked at *)
  in
  let offset (_, _, starts, _) =
    List.fold_left
      (fun r a -> union r (range_of a))
      { lo = Float.infinity; hi = Float.neg_infinity; nan = false }
      starts
  in
  (* The last key on a path, past which only indexes step: a value set there
     is one of what that key holds. *)
  let key_on path =
    List.fold_left (fun k s -> match s with Key (k, _) -> Some k | At _ -> k) None path
  in
  let indexes path =
    path <> [] && List.for_all (function At _ -> true | _ -> false) path
  in
  (* Keys the program itself writes, in a map it makes or a set or update: one
     no round has found a number stored under yet holds nothing so far. *)
  let writes = Hashtbl.create 32 in
  let rec look (e : expr) =
    match e.kind with
    | Call { func = { kind = Var c; _ }; args } when slotted c ->
        List.iteri (fun i a -> Hashtbl.replace writes (slot c i) (); look a) args
    (* A constructor passed as a function may be given anything. *)
    | Var c when slotted c -> made_outside c (Hashtbl.find arity (short c))
    | _ ->
        (match e.kind with
        | Record fs -> List.iter (fun (k, _) -> Hashtbl.replace writes k ()) fs
        | Set { path; _ } | Update { path; _ } ->
            List.iter
              (function Key (k, _) -> Hashtbl.replace writes k () | At _ -> ())
              path
        | _ -> ());
        List.iter look (Ast.children e)
  in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { value = e; _ } | Expr e | On { handler = e; _ } -> look e
      | View { place; draw; _ } ->
          look place;
          look draw
      | _ -> ())
    entries;
  let held_as ?under k t =
    match Hashtbl.find_opt stored (Option.value under ~default:k) with
    | Some r when not (Hashtbl.mem outside k) -> meet r t
    | None when Hashtbl.mem writes k && not (Hashtbl.mem outside k) -> nothing
    | _ -> t
  in
  (* Whether every use of [n] in [e] calls it with [arity] arguments. *)
  let rec only_called n arity (e : expr) =
    match e.kind with
    | Var m -> m <> n
    | Call { func = { kind = Var m; _ }; args } when m = n ->
        List.length args = arity && List.for_all (only_called n arity) args
    | _ -> List.for_all (only_called n arity) (Ast.children e)
  in
  (* Key [k] of [m]'s type, where it is closed. One stored where the type is
     open may be in a map of any type, so each type's holds it too. *)
  let typed k (m : expr option) =
    match Option.bind m type_of with
    | Some (Types.Record row) -> key_of_type added k row
    | _ -> None
  in
  let store k m r =
    gather storing k r;
    gather storing (Option.value (typed k m) ~default:(k ^ " of ?")) r
  in
  let held ?m k e =
    match typed k m with
    | Some under ->
        let t = by_type e in
        union (held_as ~under k t) (held_as ~under:(k ^ " of ?") k t)
    | None -> held_as k (by_type e)
  in
  (* The map that holds the last key of [path]. *)
  let holder path (target : expr) =
    match path with [ Key _ ] -> Some target | _ -> None
  in
  (* What a test found key [k] of name [n] holds, where [n] is still the name
     it read: a map never changes, so what was true of the key still is. *)
  let rec tested env n k =
    match env with
    | (m, r) :: _ when m = n ^ " " ^ k -> Some r
    | (m, _) :: _ when m = n -> None
    | _ :: rest -> tested rest n k
    | [] -> None
  in
  (* The tests lets name, with the names around each: see facts. So the Ints
     lets work out, by each name they read. *)
  let tests = Hashtbl.create 16 and worked = Hashtbl.create 16 in
  let rec range env (e : expr) =
    let r = range_kind env e in
    Nodes.replace ranges e r;
    r
  and range_kind env (e : expr) =
    let r = range env in
    match e.kind with
    | Int n | Hex n -> exact (Z.to_float n)
    | Float f -> exact f
    | Var n when List.mem_assoc n env -> (
        (* A name bound with nothing known, as a parameter or a pattern's, is
           still what its type allows: an Int is never NaN. *)
        let r = meet (List.assoc n env) (by_type e) in
        match List.find_opt (fun (i, _, _, _) -> i = n) !along with
        | Some (_, x, _, a) when List.mem_assoc x env ->
            meet r (plus (List.assoc x env) !a)
        | _ -> r)
    | (Get _ | Read _) when field env e <> None -> range [] (Option.get (field env e))
    | Get { key; record = { kind = Var n; _ } as record }
    | Read { target = { kind = Var n; _ } as record; path = [ Key (key, _) ] }
      when tested env n key <> None ->
        ignore (r record);
        meet (held ~m:record key e) (Option.get (tested env n key))
    | Get { key; record } ->
        ignore (r record);
        held ~m:record key e
    | Read { target; path } when key_on path <> None ->
        List.iter (fun c -> ignore (r c)) (Ast.children e);
        held ?m:(holder path target) (Option.get (key_on path)) e
    (* An element of a vector is one of the numbers the vector holds. *)
    | Read { target; path } when indexes path ->
        List.iter (fun c -> ignore (r c)) (Ast.children e);
        range_of target
    | Vector items -> List.fold_left (fun acc x -> union acc (r x)) nothing items
    | Record fs ->
        List.iter
          (fun (k, v) -> if numberless v then ignore (r v) else store k (Some e) (r v))
          fs;
        by_type e
    | Set { target; path; value } | Update { target; path; func = value } ->
        List.iter (fun c -> ignore (r c)) (Ast.children e);
        let old () =
          match key_on path with
          | Some k -> held ?m:(holder path target) k e
          | None -> range_of target
        in
        (* What an update stores is its function's, given what was there. *)
        let put =
          match (e.kind, value.kind) with
          | Set _, _ -> range_of value
          | _, Fn { params = [ b ]; body; _ } -> range ((b.name, old ()) :: env) body
          | _, Var n when not (List.mem_assoc n env) -> apply e n [] [ old () ]
          | _ -> any
        in
        (* An update's value is its function: what it stores may be a number. *)
        let kept = match e.kind with Set _ -> not (numberless value) | _ -> true in
        if kept then
          Option.iter (fun k -> store k (holder path target) put) (key_on path);
        if indexes path then union (range_of target) put else by_type e
    (* An Option's range is what its Some holds, as a match finds it: None
       holds nothing, and a Some made here what it was made with. *)
    | Var "None" -> nothing
    | Var n when Hashtbl.mem constants n -> Hashtbl.find constants n
    | Var n when Hashtbl.mem fns n && Nodes.mem passed e -> any
    | Var n when Hashtbl.mem fns n ->
        (* A function as a value may be called with anything. *)
        called n (List.map (fun _ -> any) (Hashtbl.find fns n).params);
        any
    | If { condition; then_branch; else_branch } ->
        ignore (r condition);
        union
          (range (facts env condition true) then_branch)
          (range (facts env condition false) else_branch)
    | Let { bindings; body; how = h } ->
        let rec bind env = function
          | [] -> range env body
          | ((b : binding), (v : expr)) :: rest -> (
              let after = List.map snd rest @ [ body ] in
              let uses = if h = Recursive then v :: after else after in
              match v.kind with
              | Fn l when List.for_all (only_called b.name (List.length l.params)) uses ->
                  let named = { any with nan = true } in
                  locals := (named, v) :: !locals;
                  let inner = if h = Recursive then (b.name, named) :: env else env in
                  (match Nodes.find_opt local_assumed v with
                  | Some rs -> ignore (called_with v l rs inner)
                  | None -> Nodes.replace ranges v any);
                  bind ((b.name, named) :: env) rest
              | Fn _ when h = Recursive ->
                  ignore (range env v);
                  bind ((b.name, any) :: env) rest
              | _ ->
                  let bound = (b.name, range env v) in
                  if named (type_of v) = "Bool" then
                    Hashtbl.add tests b.name (bound, v, env)
                  else if is_int v then
                    List.iter
                      (fun x ->
                        if List.mem_assoc x env then Hashtbl.add worked x (bound, v, env))
                      (List.sort_uniq compare (Rewrite.free v));
                  bind (bound :: env) rest)
        in
        bind env bindings
    | Par_let { bindings; body } ->
        range env { e with kind = Let { bindings; body; how = Names } }
    | Match { scrutinee; clauses } -> (
        ignore (r scrutinee);
        let rec bound (q : pattern) r =
          match q.pat with
          | PVar x -> [ (x, r) ]
          (* What an Option's Some holds is the Option's range. *)
          | PCtor ("Some", [ q ]) -> bound q r
          | PCtor (c, qs) when slotted c ->
              List.concat (List.mapi (fun i q -> bound q (held_as (slot c i) any)) qs)
          | _ -> List.map (fun n -> (n, any)) (names q)
        in
        let whole = Option.value (quotient scrutinee) ~default:(range_of scrutinee) in
        (* A quotient by a number kept from 0 is never None: that arm gives nothing. *)
        let arm ((pat : pattern), b) =
          let r = range (bound pat whole @ env) b in
          match pat.pat with
          | PCtor ("None", []) when quotient scrutinee <> None -> nothing
          | _ -> r
        in
        match List.map arm clauses with [] -> any | r :: rs -> List.fold_left union r rs)
    | Fn l when Nodes.mem passed e ->
        let k = key e in
        (match Hashtbl.find_opt assumed k with
        | Some rs when List.length rs = List.length l.params ->
            gather giving k (called_with e l rs env)
        | _ -> ());
        any
    | Fn l ->
        ignore (called_with e l (List.map (fun _ -> any) l.params) env);
        any
    (* A function written in place that map, map-indexed or reduce calls: its
       parameters are what the call gives it, a vector's numbers or an index. *)
    | Call
        {
          func = { kind = Var (("map" | "par/map") as n); _ };
          args = [ ({ kind = Fn ({ params = [ _ ]; _ } as l); _ } as f); v ];
        }
      when not (List.mem_assoc n env) ->
        called_with f l [ r v ] env
    (* A function of the program's that map calls is called with the vector's
       numbers, and the vector map makes holds what it gives. *)
    | Call
        {
          func = { kind = Var (("map" | "par/map") as n); _ };
          args = [ { kind = Var f; _ }; v ];
        }
      when (not (List.mem_assoc n env || List.mem_assoc f env))
           && Option.fold ~none:false
                ~some:(fun (l : lambda) -> List.length l.params = 1)
                (Hashtbl.find_opt fns f) ->
        called f [ r v ];
        Option.value (Hashtbl.find_opt gives f) ~default:nothing
    | Call
        {
          func = { kind = Var ("map-indexed" as n); _ };
          args = [ ({ kind = Fn ({ params = [ _; _ ]; _ } as l); _ } as f); v ];
        }
      when not (List.mem_assoc n env) ->
        called_with f l [ within 0. 4294967295.; r v ] env
    | Call
        {
          func = { kind = Var ("reduce" as n); _ };
          args = [ ({ kind = Fn ({ params = [ _; _ ]; _ } as l); _ } as f); init; v ];
        }
      when not (List.mem_assoc n env) ->
        (* What it gives is the start or what the function gives, again and
           again: a few times until that settles, or anything. *)
        let xs = r v in
        let rec settle acc k =
          let next = union acc (called_with f l [ acc; xs ] env) in
          if next = acc then acc
          else if k = 0 then (
            ignore (called_with f l [ by_type e; xs ] env);
            by_type e)
          else settle next (k - 1)
        in
        settle (r init) 2
    | Call { func = { kind = Var c; _ }; args } when slotted c ->
        List.iteri (fun i a -> gather storing (slot c i) (r a)) args;
        by_type e
    | Call { func = { kind = Var n; _ }; args } when not (List.mem_assoc n env) ->
        apply e n args (List.map r args)
    | Call { args; _ } when Nodes.mem through e ->
        let xs = List.map r args in
        List.fold_left
          (fun acc t ->
            union acc
              (if Hashtbl.mem fns t then apply e t args xs
               else (
                 called t xs;
                 meet (Option.value (Hashtbl.find_opt gives t) ~default:nothing)
                   (by_type e))))
          nothing
          (targets (Nodes.find through e))
    | Call { func = { kind = Var n; _ }; args }
      when List.mem_assq (List.assoc n env) !locals ->
        let f = List.assq (List.assoc n env) !locals and rs = List.map r args in
        Nodes.replace local_seen f
          (match Nodes.find_opt local_seen f with
          | Some old -> List.map2 union old rs
          | None -> rs);
        by_type e
    | _ ->
        List.iter (fun c -> ignore (r c)) (Ast.children e);
        by_type e
  (* [l], the function [f] written in place, called with [rs]: what its body
     gives. A round gathers each one's, for a printer to type its parameters. *)
  and called_with (f : expr) (l : lambda) rs env =
    Nodes.replace ranges f any;
    Nodes.replace giving_lambdas f
      (match Nodes.find_opt giving_lambdas f with
      | Some old -> List.map2 union old rs
      | None -> rs);
    range (List.combine (List.map (fun (b : binding) -> b.name) l.params) rs @ env) l.body
  and apply e n args xs =
    let float = named (type_of e) = "Float" in
    (match Hashtbl.find_opt fns n with
    | Some l when List.length l.params = List.length xs ->
        let given i (x, (a : expr)) =
          let itself (p : expr) =
            match p.kind with
            | Var m -> n = !current && Hashtbl.find_opt unchanged (n, i) = Some m
            | _ -> false
          in
          match a.kind with
          | Var _ when itself a -> nothing
          | Call { func = { kind = Var (("+" | "-") as op); _ }; args = [ p; step ] }
            when itself p && named (type_of a) = "Int" -> (
              match step.kind with
              | Int c when (op = "+") = (Z.sign c >= 0) -> { x with lo = Float.infinity }
              | Int _ -> { x with hi = Float.neg_infinity }
              | _ -> x)
          | _ -> x
        in
        let each = List.length args = List.length xs in
        called n (if each then List.mapi given (List.combine xs args) else xs)
    | _ -> ());
    match (n, xs, args) with
    (* Shifted right by k or more, a number is at most 2^k times smaller, but
       never past -1 if it is negative; nothing of a fixed type wraps. *)
    | "bit/shift-right", [ a; k ], _ when k.lo >= 0. && a.lo <= a.hi ->
        let by = Float.pow 2. k.lo in
        let lo = if a.lo < 0. then Float.min (-1.) (Float.floor (a.lo /. by)) else 0. in
        meet (by_type e) (within lo (Float.floor (Float.max a.hi 0. /. by)))
    | _ when fixed_type (type_of e) <> None -> by_type e
    (* Arithmetic on a number no round has found yet finds none either. *)
    | ( ( "+" | "-" | "*" | "/" | "inc" | "dec" | "macro/negate" | "floor" | "sqrt"
        | "abs" | "min" | "max" | "to-float" | "to-int" | "bit/shift-right"
        | "bit/shift-left" | "bit/and" | "bit/or" | "bit/xor" ),
        xs,
        _ )
      when List.exists (fun r -> r.lo > r.hi) xs ->
        nothing
    (* Floats may be infinite: inf + -inf is NaN. *)
    | ("+" | "-"), [ a; b ], _ when float ->
        let b = if n = "-" then negate b else b in
        let r = plus a b in
        if (a.lo = Float.neg_infinity && b.hi = Float.infinity)
           || (a.hi = Float.infinity && b.lo = Float.neg_infinity)
        then { r with nan = true }
        else r
    | "+", [ a; b ], _ -> plus a b
    | "-", [ a; b ], _ -> minus a b
    | "*", [ a; _ ], [ { kind = Var x; _ }; { kind = Var y; _ } ] when x = y -> square a
    | "*", [ a; b ], _ -> times a b
    | "/", [ a; b ], _ when float -> divide a b
    | "inc", [ a ], _ -> plus a (exact 1.)
    | "dec", [ a ], _ -> minus a (exact 1.)
    | "macro/negate", [ a ], _ -> negate a
    | ("floor" | "ceil" | "round" | "truncate"), [ a ], _ ->
        let f =
          match n with
          | "floor" -> Float.floor
          | "ceil" -> Float.ceil
          | "round" -> Float.round
          | _ -> Float.trunc
        in
        { a with lo = f a.lo; hi = f a.hi }
    | "abs", [ a ], _ ->
        if a.lo >= 0. then a
        else if a.hi <= 0. then negate a
        else { a with lo = 0.; hi = Float.max (-.a.lo) a.hi }
    | "sqrt", [ a ], _ ->
        {
          lo = Float.sqrt (Float.max a.lo 0.);
          hi = Float.sqrt (Float.max a.hi 0.);
          nan = a.nan || a.lo < 0.;
        }
    | ("min" | "max"), [ a; b ], _ ->
        (* NaN is ignored: where one side is NaN, the other is all there is. *)
        let pick = if n = "min" then Float.min else Float.max in
        let r = within (pick a.lo b.lo) (pick a.hi b.hi) in
        let r = if a.nan then union r b else r in
        let r = if b.nan then union r a else r in
        { r with nan = a.nan && b.nan }
    | "to-float", [ a ], _ -> a
    (* Rounding to 32 bits never changes the order of two numbers. *)
    | "float/single", [ a ], _ ->
        let single x = Int32.float_of_bits (Int32.bits_of_float x) in
        { a with lo = single a.lo; hi = single a.hi }
    | "Some", [ a ], _ -> a
    | "bit/shift-left", [ a; k ], _ when k.lo >= 0. && k.hi < 64. ->
        times a (within (Float.pow 2. k.lo) (Float.pow 2. k.hi))
    (* An and with a side that is never negative is between 0 and that side. *)
    | "bit/and", [ a; b ], _ when a.lo >= 0. || b.lo >= 0. ->
        let top r = if r.lo >= 0. then r.hi else Float.infinity in
        within 0. (Float.min (top a) (top b))
    (* Two that fit in n bits, sign and all, give one that does; two that are
       never negative, one that isn't. *)
    | ("bit/and" | "bit/or" | "bit/xor"), [ a; b ], _ ->
        let ends = List.map Float.abs [ a.lo; a.hi; b.lo; b.hi ] in
        let m = List.fold_left Float.max 0. ends in
        let top = Float.pow 2. (Float.ceil (Float.log2 (m +. 1.))) in
        within (if a.lo >= 0. && b.lo >= 0. then 0. else -.top) (top -. 1.)
    | "to-int", [ a ], [ x ] when named (type_of x) = "Float" ->
        let t = { lo = Float.trunc a.lo; hi = Float.trunc a.hi; nan = false } in
        if a.nan || Float.abs a.lo = Float.infinity || Float.abs a.hi = Float.infinity
        then union t (exact 0.)
        else t
    | "to-int", [ a ], _ -> a
    | "count", _, _ -> within 0. 4294967295.
    (* A vector's numbers: what each of these makes holds. *)
    | "repeat", [ _; x ], _ -> x
    | "buffer", [ v ], _ -> v
    | ("conj" | "cons" | "vector/concat"), [ a; b ], _ -> union a b
    | ("take" | "drop" | "filter" | "remove" | "rest" | "reverse" | "sort"), xs, _ ->
        List.nth xs (List.length xs - 1)
    | "range", [ n ], _ -> within 0. (n.hi -. 1.)
    | "range", [ a; b ], _ -> within a.lo (b.hi -. 1.)
    | ("first" | "last"), [ v ], _ -> v
    | "option/or", [ _; _ ], [ o; _ ] when quotient o <> None -> Option.get (quotient o)
    | "option/or", [ o; d ], _ -> union (meet o (by_type e)) d
    | _ when Hashtbl.mem fns n && Hashtbl.mem gives n ->
        meet (Hashtbl.find gives n) (by_type e)
    (* A call before any round has found what the function gives: nothing yet,
       as its body is looked at with this call's numbers in the next round. *)
    | _ when match Hashtbl.find_opt fns n with
             | Some l -> List.length l.params = List.length xs
             | None -> false -> nothing
    | _ -> by_type e
  (* What [env] knows where [c] is [truth]. *)
  and facts env (c : expr) truth =
    let at env x = List.find_opt (fun (m, _) -> m = x) env in
    (* What an Int a let worked out from n is, from what n is now, by sums and
       products of what it reads: it stays what it was where every name it
       reads is still the one it read. *)
    let rec again env' (e : expr) =
      let all op args =
        match List.map (again env') args with
        | a :: rest -> List.fold_left op a rest
        | [] -> by_type e
      in
      match e.kind with
      | Var x when List.mem_assoc x env' -> List.assoc x env'
      | Call { func = { kind = Var ("+" | "*" as op); _ }; args }
        when not (List.mem_assoc op env') ->
          all (if op = "+" then plus else times) args
      | Call { func = { kind = Var "-"; _ }; args = [ a; b ] }
        when not (List.mem_assoc "-" env') ->
          minus (again env' a) (again env' b)
      | _ -> Option.value (Nodes.find_opt ranges e) ~default:(by_type e)
    in
    let worked_out env n env' =
      List.fold_left
        (fun acc ((m, r) as bound, v, before) ->
          let same x =
            match (at env x, at before x) with Some a, Some b -> a == b | a, b -> a = b
          in
          let still = match at env m with Some b -> b == bound | None -> false in
          if still && List.for_all same (Rewrite.free v) then
            (m, meet r (again env' v)) :: acc
          else acc)
        env' (Hashtbl.find_all worked n)
    in
    let rec refine env (x : expr) r =
      match x.kind with
      | Var n when List.mem_assoc n env -> worked_out env n ((n, r) :: env)
      | Get { key; record = { kind = Var n; _ } }
      | Read { target = { kind = Var n; _ }; path = [ Key (key, _) ] }
        when List.mem_assoc n env ->
          (n ^ " " ^ key, r) :: env
      (* An Int's Float is the Int itself while it is a safe integer. *)
      | Call { func = { kind = Var "to-float"; _ }; args = [ i ] } when is_int i ->
          let big = 9007199254740992. in
          let lo = if r.lo > -.big then r.lo else Float.neg_infinity in
          let hi = if r.hi < big then r.hi else Float.infinity in
          refine env i (meet (range env i) { lo; hi; nan = false })
      | _ -> env
    in
    match c.kind with
    | Call { func = { kind = Var (("<" | ">" | "<=" | ">=") as op); _ }; args = [ a; b ] }
      ->
        let a, b, strict =
          match op with
          | "<" -> (a, b, true)
          | ">" -> (b, a, true)
          | "<=" -> (a, b, false)
          | _ -> (b, a, false)
        in
        let int = is_int a and ra = range env a and rb = range env b in
        let ra, rb =
          if truth then order ~strict ~int ~sure:true ra rb
          else
            let rb, ra = order ~strict:(not strict) ~int ~sure:false rb ra in
            (ra, rb)
        in
        refine (refine env a ra) b rb
    (* An Int that is c, or isn't, where c is the end of its range, as a loop
       that stops at c finds. *)
    | Call { func = { kind = Var "="; _ }; args = [ a; b ] } when is_int a ->
        let ra = range env a and rb = range env b in
        let other r x =
          if x.lo <> x.hi then r
          else if r.hi = x.lo && r.lo < x.lo then { r with hi = r.hi -. 1. }
          else if r.lo = x.lo && r.hi > x.lo then { r with lo = r.lo +. 1. }
          else r
        in
        if truth then refine (refine env a (meet ra rb)) b (meet ra rb)
        else refine (refine env a (other ra rb)) b (other rb ra)
    | Call { func = { kind = Var "not"; _ }; args = [ x ] } -> facts env x (not truth)
    (* A name a let gave a test is that test, while every name the test reads
       is still the one it read. *)
    | Var n -> (
        let at env x = List.find_opt (fun (m, _) -> m = x) env in
        let same env' x =
          match (at env x, at env' x) with
          | Some a, Some b -> a == b
          | a, b -> a = b
        in
        match at env n with
        | Some bound -> (
            let named = Hashtbl.find_all tests n in
            match List.find_opt (fun (b, _, _) -> b == bound) named with
            | Some (_, v, env') when List.for_all (same env') (Rewrite.free v) ->
                facts env v truth
            | _ -> env)
        | None -> env)
    | If { condition; then_branch; else_branch = { kind = Bool false; _ } } when truth ->
        facts (facts env condition true) then_branch true
    | If { condition; then_branch = { kind = Bool true; _ }; else_branch } when not truth
      ->
        facts (facts env condition false) else_branch false
    (* The same with the test turned round, as an if on (not c) is printed. *)
    | If { condition; then_branch = { kind = Bool false; _ }; else_branch } when truth ->
        facts (facts env condition false) else_branch true
    | If { condition; then_branch; else_branch = { kind = Bool true; _ } } when not truth
      ->
        facts (facts env condition true) then_branch false
    | _ -> env
  in
  (* The whole numbers a function compares Ints with, constants included: a
     parameter's range still growing after three rounds widens through them,
     then to infinity, so a loop counted up to a constant keeps that bound. *)
  let constants_written = Hashtbl.create 16 in
  List.iter
    (fun (top, _, _) ->
      match top with
      | Def { name; value = { kind = Int n | Hex n; _ }; _ } when plain name.name ->
          Hashtbl.replace constants_written name.name (Z.to_float n)
      | _ -> ())
    entries;
  let rec fixed_value (e : expr) =
    match e.kind with
    | Int n | Hex n -> Some (Z.to_float n)
    | Var n -> Hashtbl.find_opt constants_written n
    | Call { func = { kind = Var (("+" | "-" | "*") as op); _ }; args = [ a; b ] } -> (
        match (fixed_value a, fixed_value b) with
        | Some a, Some b ->
            Some (match op with "+" -> a +. b | "-" -> a -. b | _ -> a *. b)
        | _ -> None)
    | Call { func = { kind = Var (("inc" | "dec") as op); _ }; args = [ a ] } ->
        Option.map (fun a -> if op = "inc" then a +. 1. else a -. 1.) (fixed_value a)
    | _ -> None
  in
  let thresholds_of (l : lambda) =
    let found = ref [] in
    let rec walk (e : expr) =
      (match e.kind with
      | Call { func = { kind = Var ("=" | "<" | ">" | "<=" | ">="); _ }; args } ->
          List.iter
            (fun a -> Option.iter (fun v -> found := v :: !found) (fixed_value a))
            args
      | _ -> ());
      List.iter walk (Ast.children e)
    in
    walk l.body;
    List.sort_uniq compare !found
  in
  let thresholds = Hashtbl.create 16 in
  Hashtbl.iter (fun n l -> Hashtbl.replace thresholds n (thresholds_of l)) fns;
  let to_threshold ts old r =
    let up = List.find_opt (fun t -> t >= r.hi) ts
    and down = List.find_opt (fun t -> t <= r.lo) (List.rev ts) in
    {
      r with
      lo =
        (if r.lo < old.lo then Option.value down ~default:Float.neg_infinity else r.lo);
      hi = (if r.hi > old.hi then Option.value up ~default:Float.infinity else r.hi);
    }
  in
  let narrowing = ref false in
  let given_rounds = Hashtbl.create 64 and stored_rounds = Hashtbl.create 32 in
  let local_rounds = Nodes.create 16 in
  let pass () =
    Hashtbl.reset seen;
    Nodes.reset local_seen;
    locals := [];
    Hashtbl.reset tests;
    Hashtbl.reset worked;
    Hashtbl.reset giving;
    Hashtbl.reset storing;
    Nodes.reset giving_lambdas;
    Hashtbl.iter (fun _ ((_, _, _, a) as d) -> a := offset d) derived;
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name; value = { kind = Fn l; _ }; _ } when Hashtbl.mem fns name.name -> (
            match Hashtbl.find_opt assumed name.name with
            | Some rs ->
                current := name.name;
                along := Hashtbl.find_all derived name.name;
                ignore
                  (range
                     (List.combine (List.map (fun (b : binding) -> b.name) l.params) rs)
                     l.body);
                (* What it gives by calling itself last is what it gives: only
                   its other ways out add to it. *)
                gather giving name.name
                  (List.fold_left
                     (fun r w -> union r (range_of w))
                     nothing (exits name.name l.body));
                current := "";
                along := []
            | None -> ())
        | Def { name; value; _ } ->
            let r = range [] value in
            if plain name.name then Hashtbl.replace constants name.name r
        | Expr e | On { handler = e; _ } -> ignore (range [] e)
        | View { place; draw; _ } ->
            ignore (range [] place);
            ignore (range [] draw)
        | _ -> ())
      entries;
    let settled table round rounds =
      Hashtbl.fold
        (fun k r changed ->
          let next =
            match Hashtbl.find_opt table k with
            | None -> r
            | Some old when !narrowing -> meet old r
            | Some old when union old r = old -> old
            | Some old ->
                let n = Option.value (Hashtbl.find_opt rounds k) ~default:0 in
                Hashtbl.replace rounds k (n + 1);
                if n >= 9 then widened old (union old r) else union old r
          in
          if Hashtbl.find_opt table k = Some next then changed
          else (
            Hashtbl.replace table k next;
            true))
        round false
    in
    let gave = settled gives giving given_rounds in
    let held = settled stored storing stored_rounds in
    (* A function's parameters, from the last round's and this round's calls;
       [ts], the numbers its body compares with. A parameter widens by how often
       it has grown, which [grown i] counts, not by how often it was looked at. *)
    let next_params grown ts old rs =
      if !narrowing then List.map2 meet old rs
      else
        List.mapi
          (fun i (o, r) ->
            let j = union o r in
            if j = o then o
            else
              let k = grown i in
              if k >= 3 && k < 9 then to_threshold ts o j
              else if k >= 9 then widened o j
              else j)
          (List.combine old rs)
    in
    let grown table key i =
      let k = Option.value (Hashtbl.find_opt table (key, i)) ~default:0 in
      Hashtbl.replace table (key, i) (k + 1);
      k
    in
    let called =
      Hashtbl.fold
      (fun n rs changed ->
        let next =
          match Hashtbl.find_opt assumed n with
          | None -> rs
          | Some old ->
              let ts = Option.value (Hashtbl.find_opt thresholds n) ~default:[] in
              next_params (grown rounds n) ts old rs
        in
        if Hashtbl.find_opt assumed n = Some next then changed
        else (
          Hashtbl.replace assumed n next;
          true))
      seen false
    in
    let called_inside =
      Nodes.fold
        (fun f rs changed ->
          let next =
            match (Nodes.find_opt local_assumed f, f.kind) with
            | Some old, Fn l ->
                let table =
                  match Nodes.find_opt local_rounds f with
                  | Some t -> t
                  | None ->
                      let t = Hashtbl.create 4 in
                      Nodes.replace local_rounds f t;
                      t
                in
                next_params (grown table ()) (thresholds_of l) old rs
            | _ -> rs
          in
          if Nodes.find_opt local_assumed f = Some next then changed
          else (
            Nodes.replace local_assumed f next;
            true))
        local_seen false
    in
    gave || held || called || called_inside
    || Hashtbl.fold
         (fun _ ((_, _, _, a) as d) moved -> moved || offset d <> !a)
         derived false
  in
  let rec settle k =
    if k = 0 then (
      Nodes.reset ranges;
      false)
    else if pass () then settle (k - 1)
    else true
  in
  (* Widening keeps a loop's counter from growing round after round, but loses
     the bound its test gives; from ranges that hold, a few rounds without it
     find that bound again, and every round's ranges still hold. *)
  if settle 100 then (
    narrowing := true;
    let rec narrow k = if k > 0 && pass () then narrow (k - 1) in
    narrow 10;
    Nodes.iter (Nodes.replace lambdas) giving_lambdas;
    (* What the functions a parameter may be take and give, for [fn_params]: a
       printer may type the parameter with them. *)
    Hashtbl.iter
      (fun k ts ->
        let one t =
          Option.map
            (fun rs -> (rs, Option.value (Hashtbl.find_opt gives t) ~default:nothing))
            (Hashtbl.find_opt assumed t)
        in
        match List.filter_map one ts with
        | [] -> ()
        | f :: fs ->
            let join (rs, r) (rs', r') =
              if List.length rs = List.length rs' then
                (List.map2 union rs rs', union r r')
              else (List.map (fun _ -> any) rs, any)
            in
            Hashtbl.replace fn_params k (List.fold_left join f fs))
      flows;
    (* What each key holds, for [keys]: a printer may give a field its type. *)
    Hashtbl.iter
      (fun n r ->
        match String.index_opt n ' ' with
        | Some i when not (Hashtbl.mem outside (String.sub n 0 i)) ->
            let open_ = String.sub n 0 i ^ " of ?" in
            Hashtbl.replace keys n
              (union r (Option.value (Hashtbl.find_opt stored open_) ~default:nothing))
        | None when not (Hashtbl.mem outside n) -> Hashtbl.replace keys n r
        | _ -> ())
      stored);
  range_of

(* The length of every vector a key of a closed map type holds, where all have
   one: each map made gives it one of that length, and each change keeps it,
   as a set does at an index the ranges keep from the end, where it would add.
   True of the first map, and kept by every change after, it is true of all,
   so a read or set the ranges keep inside needs no test. So for a parameter
   of a function only ever called, from what each call gives it, and for
   what a function gives. [close] gives a type its keys, as the printer does;
   [outside] tells keys values from outside fill, and [plain] a name defined
   once. *)
type length = Not_yet | Is of int | Varies

let lengths ~added ~(range : expr -> range) ~outside ~close ~plain entries =
  let join a b =
    match (a, b) with
    | Not_yet, x | x, Not_yet -> x
    | Is m, Is n when m = n -> a
    | _ -> Varies
  in
  (* What each key holds, as "k of keys", each plain name, as "= name", each
     parameter, as "( f j", and what each function gives, as ") f": a round
     reads the last round's and gathers its own. *)
  let stored = Hashtbl.create 16 and storing = Hashtbl.create 16 in
  let gather k l =
    Hashtbl.replace storing k
      (join l (Option.value (Hashtbl.find_opt storing k) ~default:Not_yet))
  in
  let last k = Option.value (Hashtbl.find_opt stored k) ~default:Not_yet in
  (* A key of a map whose type is open, "k of ?", may be any type's k: what is
     stored there, and the indexes a set there may add at, as the last round
     found them. *)
  let open_sets = ref [] and opened = ref [] in
  let held tk =
    let k = String.sub tk 0 (String.index tk ' ') in
    let adds n (k', r) = k' = k && r.lo <= float n && float n <= r.hi in
    match join (last tk) (last (k ^ " of ?")) with
    | _ when Hashtbl.mem outside k -> Varies
    | Is n when List.exists (adds n) !opened -> Varies
    | l -> l
  in
  let fields t =
    match Option.map close t with Some (Types.Record row) -> Some row | _ -> None
  in
  let key t k =
    let typed = Option.bind (fields t) (key_of_type added k) in
    Option.value typed ~default:(k ^ " of ?")
  in
  (* The type of what a step reads from a value of type t. *)
  let step t = function
    | Key (k, _) -> Option.bind (fields t) (fun r -> List.assoc_opt k (Types.fields r))
    | At _ -> (
        match Option.map close t with
        | Some (Con (("Vector" | "Buffer"), a :: _)) -> Some a
        | _ -> None)
  in
  let _, as_value = Rewrite.uses entries in
  let defined = Hashtbl.create 64 in
  List.iter
    (function Def { name; _ }, _, _ -> Hashtbl.add defined name.name () | _ -> ())
    entries;
  let called f =
    List.length (Hashtbl.find_all defined f) = 1 && not (Hashtbl.mem as_value f)
  in
  let param f j = Printf.sprintf "( %s %d" f j in
  let exact (e : expr) =
    let r = range e in
    if r.lo = r.hi && Float.is_integer r.lo && Float.abs r.lo < 1e15 then
      Is (max 0 (int_of_float r.lo))
    else Varies
  in
  (* A set at [index] keeps length l, unless the index may be just past its end. *)
  let kept l (index : expr) =
    let r = range index in
    match l with Is n when r.lo <= float n && float n <= r.hi -> Varies | l -> l
  in
  let rec len env (e : expr) =
    let walk () = List.iter (fun c -> ignore (len env c)) (Ast.children e) in
    match e.kind with
    | Var n -> (
        match List.assoc_opt n env with
        | Some l -> l
        | None -> if plain n then last ("= " ^ n) else Varies)
    | Vector es ->
        walk ();
        Is (List.length es)
    | Record fs ->
        List.iter (fun (k, v) -> gather (key (type_of e) k) (len env v)) fs;
        Varies
    | Call { func = { kind = Var f; _ }; args } when not (List.mem_assoc f env) -> (
        match (f, args, List.map (len env) args) with
        | "repeat", [ n; _ ], _ -> exact n
        | "buffer", _, [ l ] -> l
        | ("map" | "map-indexed"), _, [ _; l ] -> l
        | "range", [ b ], _ -> exact b
        | "range", [ a; b ], _ -> (
            match (exact a, exact b) with Is a, Is b -> Is (max 0 (b - a)) | _ -> Varies)
        | _, _, ls when called f ->
            List.iteri (fun j l -> gather (param f j) l) ls;
            last (") " ^ f)
        | _ -> Varies)
    | Get { key = k; record } ->
        ignore (len env record);
        held (key (type_of record) k)
    | Read { target; path } -> (
        walk ();
        match List.rev path with
        | Key (k, _) :: before ->
            held (key (List.fold_left step (type_of target) (List.rev before)) k)
        | _ -> Varies)
    | Set { target; path; value } | Update { target; path; func = value } -> (
        List.iter (function At i -> ignore (len env i) | Key _ -> ()) path;
        let l = len env target and v = len env value in
        let set = match e.kind with Set _ -> true | _ -> false in
        (* Each key on the path: given a value, set at an index, or kept. *)
        let rec changes t = function
          | (Key (k, _) as s) :: rest ->
              let tk = key t k in
              (match rest with
              | [] when set -> gather tk v
              | [] -> gather tk Varies
              | [ At i ] when set ->
                  if String.ends_with ~suffix:" of ?" tk then
                    open_sets := (k, range i) :: !open_sets
                  else gather tk (kept (held tk) i)
              | _ -> ());
              changes (step t s) rest
          | (At _ as s) :: rest -> changes (step t s) rest
          | [] -> ()
        in
        changes (type_of target) path;
        match path with [ At i ] when set -> kept l i | At _ :: _ -> l | _ -> Varies)
    | Let { bindings; body; how = Recursive } ->
        let env = List.map (fun ((b : binding), _) -> (b.name, Varies)) bindings @ env in
        List.iter (fun (_, v) -> ignore (len env v)) bindings;
        len env body
    | Let { bindings; body; _ } ->
        len
          (List.fold_left (fun env ((b : binding), v) -> (b.name, len env v) :: env) env
             bindings)
          body
    | Par_let { bindings; body } ->
        len (List.map (fun ((b : binding), v) -> (b.name, len env v)) bindings @ env) body
    | Fn l ->
        let params = List.map (fun (b : binding) -> (b.name, Varies)) l.params in
        ignore (len (params @ env) l.body);
        Varies
    | If { condition; then_branch; else_branch } ->
        ignore (len env condition);
        join (len env then_branch) (len env else_branch)
    | Match { scrutinee; clauses } ->
        ignore (len env scrutinee);
        List.fold_left
          (fun l (q, b) ->
            join l (len (List.map (fun n -> (n, Varies)) (Ast.names q) @ env) b))
          Not_yet clauses
    | _ ->
        walk ();
        Varies
  in
  let round () =
    Hashtbl.reset storing;
    open_sets := [];
    List.iter
      (fun (top, _, _) ->
        match top with
        | Def { name; value = { kind = Fn l; _ }; _ } when called name.name ->
            let given j (b : binding) = (b.name, last (param name.name j)) in
            gather (") " ^ name.name) (len (List.mapi given l.params) l.body)
        | Def { name; value = e; _ } -> gather ("= " ^ name.name) (len [] e)
        | Expr e | On { handler = e; _ } -> ignore (len [] e)
        | View { place; draw; _ } ->
            ignore (len [] place);
            ignore (len [] draw)
        | _ -> ())
      entries;
    let same =
      Hashtbl.length storing = Hashtbl.length stored
      && Hashtbl.fold (fun k l same -> same && last k = l) storing true
    in
    Hashtbl.reset stored;
    Hashtbl.iter (Hashtbl.replace stored) storing;
    opened := !open_sets;
    same
  in
  let rec settled k = k > 0 && (round () || settled (k - 1)) in
  let settled = settled 50 in
  let known = function Is n when settled -> Some n | _ -> None in
  ((fun tk -> known (held tk)), fun f j -> known (last (param f j)))
