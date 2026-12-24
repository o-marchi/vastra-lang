(* Hindley–Milner inference with levels (Rémy), rows (Leijen, "Extensible
   records with scoped labels") and constrained variables (number, comparable,
   equatable, as in Elm, integer and encodable). The order of operations decides which
   error is reported first and the order of keys in displayed rows: keep it
   stable. *)

open Types
module Env = Map.Make (String)
module Ints = Map.Make (Int)

(* Constructor fields use [Gen i] for the type's parameters. [shape]: the map
   type a type names instead. *)
type typedef = {
  params : int;
  ctors : (string * Types.t list) list;
  equatable : bool;
  shape : Types.t option;
  words : (string * string) list; (* each constructor's outside word *)
  holds_itself : bool; (* a named map that holds itself is kept as its name *)
  defaults : (int * string * Types.default) list; (* of the [i]th map in it, a key's *)
  marked : (string * Types.t list) list;
      (* [shape], under "", and the fields of [ctors] that hold types with defaults,
         marked *)
}

(* The defaults of the [i]th map in a type. *)
let defaults i def =
  List.filter_map (fun (j, k, v) -> if i = j then Some (k, v) else None) def.defaults

let marked_shape def shape =
  match List.assoc_opt "" def.marked with Some [ marked ] -> marked | _ -> shape

(* The platforms code runs on, unless it says otherwise. *)
let platforms = [ "native"; "js" ]

(* The module being defined, the platforms it runs on, and the names it brought in
   with :require. *)
type scope = {
  module_ : string option;
  runs_on : string list;
  aliases : (string * string) list;
  refers : (string * string) list;
}

(* A name's unknown: open, or fixed to a type by a use, which an error
   over a disagreement names ("by `add`", "at app.vas:3"). *)
type unknown = Open of constr option | Fixed of Types.t * string

type env = {
  vars : scheme Env.t;
  types : typedef Env.t; (* by key: see [type_key] *)
  ctors : string Env.t; (* constructor → its type's key *)
  suspended : string Env.t; (* definition → the redefinition that suspended it *)
  scope : scope;
  type_versions : int Env.t; (* types whose definition changed *)
  unknowns : unknown Ints.t;
  changing : string Env.t; (* the names the files' code set!s, and where *)
  messages : Types.t option; (* the messages the page's handlers and views share *)
  waiting : string list; (* functions used above their definition: see [ahead] *)
  undecided : (env -> unit) list; (* checks of what they do, left for the last form *)
}

(* Where a type's current definition is: its name, then a number for each
   version. Values of an older version keep it, and never meet the new one. *)
let type_key env name =
  match Env.find_opt name env.type_versions with
  | Some v -> name ^ " " ^ string_of_int v
  | None -> name

(* A named map stands for its map, as if written where it is used, so the
   types in it are their current versions. *)
let rec current env = function
  | Con (key, args) ->
      let name = List.hd (String.split_on_char ' ' key) in
      Con (type_key env name, List.map (current env) args)
  | Fun (ps, r, a) -> Fun (List.map (current env) ps, current env r, current env a)
  | Record row -> Record (current env row)
  | Row_extend (k, t, rest) -> Row_extend (k, current env t, current env rest)
  | t -> t

(* A name as you would type it here, the reverse of Session.resolve:
   plain where a plain name reaches it, else through an alias, else qualified. *)
let shown env name =
  let name = List.hd (String.split_on_char ' ' name) in
  match String.rindex_opt name '/' with
  | None -> name
  | Some i -> (
      let m = String.sub name 0 i in
      let x = String.sub name (i + 1) (String.length name - i - 1) in
      let own = env.scope.module_ in
      let mine x =
        Option.fold own ~none:false ~some:(fun o ->
            let q = o ^ "/" ^ x in
            Env.mem q env.vars || Env.mem q env.types || Env.mem q env.ctors)
      in
      if own = Some m || (List.assoc_opt x env.scope.refers = Some name && not (mine x))
      then x
      else
        match List.find_opt (fun (_, q) -> q = m) env.scope.aliases with
        | Some (a, _) -> a ^ "/" ^ x
        | None -> name)

(* What a plain [name] typed here may be, the nearest first. *)
let spelled env name =
  let own = Option.map (fun m -> m ^ "/" ^ name) env.scope.module_ in
  Option.to_list own @ Option.to_list (List.assoc_opt name env.scope.refers) @ [ name ]

let primitive n =
  {
    params = n;
    ctors = [];
    equatable = true;
    shape = None;
    words = [];
    holds_itself = false;
    defaults = [];
    marked = [];
  }

let empty_env =
  {
    vars = Env.empty;
    types =
      Env.of_list
        (List.map (fun t -> (Num.name t, primitive 0)) Num.all
        @ [
          ("String", primitive 0);
          ("Bool", primitive 0);
          ("Unit", primitive 0);
          ("Vector", primitive 1);
          ("Buffer", primitive 1);
          ("Form", { (primitive 0) with equatable = false });
          ("Task", { (primitive 1) with equatable = false });
          ("Running", { (primitive 0) with equatable = false });
        ]);
    ctors = Env.empty;
    suspended = Env.empty;
    scope = { module_ = None; runs_on = platforms; aliases = []; refers = [] };
    type_versions = Env.empty;
    unknowns = Ints.empty;
    changing = Env.empty;
    messages = None;
    waiting = [];
    undecided = [];
  }

type var_state =
  | Unbound of int * constr option
  (* level, constraint *)
  | Link of Types.t

type unify_error =
  | Mismatch of Types.t * Types.t
  | Arity of { expected : int; found : int }
  | Occurs of int * Types.t
  | Missing_key of { key : string; available : string list }
  | Extra_key of string
  | Recursive_row
  | Key of string * Types.t * Types.t * unify_error (* at this key of two maps *)
  | Inside of unify_error (* inside a vector, a constructor or a function *)
  | Outside of held * Num.fixed (* a literal this type does not hold *)

(* A literal a number variable must hold, and the generic function it
   comes from, if it isn't written here. *)
and held = Z.t * string option

exception Unify of unify_error
exception More_errors

(* A function used above its definition, whose type has errors that its uses don't. *)
exception More_ahead of string * scheme

(* Where code is, for what may change the file's names: the top level
   (the file, a handler, the prompt), a macro, or a function, named or not,
   at a point that runs when its task runs (after an @) or when it is called. *)
type place =
  | Top
  | Macro_body
  | View_body
  | In_fn of string option

type site =
  | Argument of { index : int; func : string option; origin : string option }
  | Callee of string option
  | Condition of string option (* the macro that wrote the if *)
  | Branches of string option
  | No_else of string option
  | Key_access of string
  | Changed_key of string
  | Given_key of string (* an optional one *)
  | Path_step
  | Path_index
  | Kept_element
  | Kept_type of string * string (* a name a change keeps, and the forms *)
  | Awaited
  | Returned of { index : int; func : string option; origin : string option }
    (* the body of a function passed as an argument *)
  | Element
  | Pattern
  | Clauses of string option (* the macro that wrote the match *)
  | Platforms of string option (* the platform of the one clause written *)
  | Recursion of string
  | Unquoted
  | Message (* the file's messages *)
  | View_html
  | View_pixels
  | Written of string (* a name and the type written for it *)
  | Gives of string (* a function's parameters and the type written after them *)
  | Untold of string (* a native no written type told *)

(* Code that changes nothing, inside code that may: what its error says of it. *)
type quiet = { why : string; only : string; note : string }

(* A call that may act, as written. *)
type call = {
  made : Ast.expr;
  action : Types.t; (* whether it acts *)
  quiet : quiet option; (* where it is, if nothing may change there *)
  mutable line : Types.t option; (* what it gives, as a line of a body, which drops it *)
}

(* A function around the code being checked, and whether it waits with @. *)
type around = { named : string option; does : Types.t; mutable waits : bool }

(* [passed], of type [its], given to the optional key [at_key] before anything says
   whether it is the Option or what one holds, of type [inner]: see [decide]. [slot] is
   what goes to the key then. *)
type unsure = {
  passed : Ast.expr;
  its : Types.t;
  inner : Types.t;
  at_key : string;
  slot : Ast.expr;
}

type checker = {
  platform : string option; (* the one checked for; none in a macro *)
  env : env;
  mutable locals : (string * scheme) list;
  table : var_state Dynarray.t;
  mutable level : int;
  mutable self : scheme option; (* a function's own name, inside its body *)
  mutable generic : int list; (* the number variables generic functions are told *)
  mutable apart : (unit -> unit) list; (* checks that clauses can match, before [later] *)
  mutable later : (unit -> unit) list; (* notes for running code, once types are known *)
  holds : (int, held * held) Hashtbl.t; (* the lowest and highest a number variable must hold *)
  mutable unknowns : unknown Ints.t; (* the names' unknowns, as this check leaves them *)
  stand_ins : (int, Types.t) Hashtbl.t; (* an unknown's variable in this check *)
  named : (int, int * string) Hashtbl.t; (* and back: a variable's unknown *)
  opened : int option; (* a fixed unknown taken as open, to see if an error is over it *)
  mutable around : (string * scheme) list;
      (* the same, for the function as written: the functions @ makes are not *)
  mutable making : string list; (* the names functions made in a let's value use *)
  mutable made : (scheme * string list) list; (* and those of each let, by its scheme *)
  mutable place : place;
  mutable naming : string option; (* the name of the function inferred next *)
  mutable acts : Types.t; (* whether the function being inferred acts *)
  mutable calls : call list; (* its calls that may act, newest first *)
  mutable params : (string * scheme) list; (* the parameters of the functions around *)
  mutable quiet : quiet option; (* the code is where nothing may change *)
  (* The functions around, up to the first with a name; none in code that isn't in one
     with a name, as a handler's, which reads every name. *)
  mutable readers : around list;
  mutable last : (env -> unit) list; (* checks once the environment is known *)
  mutable undecided : (env -> unit) list; (* and those left to the last form *)
  mutable messages : Types.t option; (* the file's messages, as far as known *)
  mutable origin : string option; (* the macro that made that function *)
  (* Each local's type, and each pattern variable's. *)
  mutable bound : (Ast.binding * Types.t) list;
  mutable matched : (Ast.pattern * Types.t) list;
  (* The written types with marks, and the functions and names whose types have them. *)
  mutable written : (Reader.node * Types.t) list;
  mutable marks : (Ast.expr * Types.t) list;
  (* The natives waiting to be told a written type, with what they give
     otherwise. *)
  mutable telling : (Types.t * Types.t * Ast.expr) list;
  mutable unsure : unsure list; (* the oldest first *)
  (* Where each variable was fixed, in this check: an error underlines it too,
     and the place being checked. *)
  fixed : (int, Reader.span) Hashtbl.t;
  mutable checking : Reader.span;
  mutable met : (Types.t * Types.t) list; (* named maps that hold themselves, compared *)
  (* What the variables unify has set were, newest first, and what matches ask
     of them, to weigh again. *)
  mutable trail : (int * var_state) list;
  mutable weighing : asked list;
  errors : (int, scheme) Hashtbl.t; (* see [with_all_errors] *)
  trying : bool; (* see [errors_ahead] *)
}

let checker ?(errors = Hashtbl.create 1) ?(trying = false) ?platform env =
  {
    platform;
    env;
    locals = [];
    table = Dynarray.create ();
    level = 1;
    self = None;
    generic = [];
    apart = [];
    later = [];
    holds = Hashtbl.create 8;
    unknowns = env.unknowns;
    stand_ins = Hashtbl.create 4;
    named = Hashtbl.create 4;
    opened = None;
    around = [];
    making = [];
    made = [];
    place = Top;
    naming = None;
    acts = Types.plain;
    calls = [];
    params = [];
    quiet = None;
    readers = [];
    last = [];
    undecided = [];
    messages = env.messages;
    origin = None;
    bound = [];
    matched = [];
    written = [];
    marks = [];
    telling = [];
    unsure = [];
    fixed = Hashtbl.create 8;
    checking = Diagnostic.nowhere;
    met = [];
    trail = [];
    weighing = [];
    errors;
    trying;
  }

let later c note = c.later <- note :: c.later

let fresh_at ?constr c level =
  Dynarray.add_last c.table (Unbound (level, constr));
  Var (Dynarray.length c.table - 1)

let fresh ?constr c = fresh_at ?constr c c.level

let state c v =
  match Dynarray.get c.table v with Unbound (l, k) -> (l, k) | Link _ -> (c.level, None)

let level_of c v = fst (state c v)

let rec resolve c = function
  | Var v as ty -> (
      match Dynarray.get c.table v with Link t -> resolve c t | Unbound _ -> ty)
  | Con ("macro/Defaults", [ t; _ ]) -> resolve c t
  | Con ("macro/Maybe", [ v ]) as ty -> (
      match resolve c v with Con ("macro/There", [ t ]) -> resolve c t | _ -> ty)
  | Row_extend (_, Con ("macro/Maybe", [ v ]), rest) as ty ->
      if resolve c v = gone then resolve c rest else ty
  | ty -> ty

(* An unknown left open shows as itself. [lazily]: so does one this check
   fixed, as the session keeps it. *)
let rec zonk ?(lazily = false) c ty =
  match ty with
  | Var v -> (
      match (Dynarray.get c.table v, Hashtbl.find_opt c.named v) with
      | Link _, Some (u, owner) when lazily -> Unknown (u, owner)
      | Link t, _ -> zonk ~lazily c t
      | Unbound _, Some (u, owner) -> Unknown (u, owner)
      | Unbound _, None -> ty)
  | Con (n, args) -> Con (n, List.map (zonk ~lazily c) args)
  | Fun (ps, r, e) ->
      Fun (List.map (zonk ~lazily c) ps, zonk ~lazily c r, zonk ~lazily c e)
  | Record row -> Record (zonk ~lazily c row)
  | Row_extend (k, f, rest) -> row_extend k (zonk ~lazily c f) (zonk ~lazily c rest)
  | ty -> ty

(* [f] on the types in a constraint: a child's html, and what matches ask. *)
let rec map_constr f = function
  | Child h -> Child (f h)
  | Asked (k, asks) ->
      let k = Option.map (map_constr f) k in
      let ask a = { a with value = f a.value; takes = Util.map_in_order f a.takes } in
      Asked (k, Util.map_in_order ask asks)
  | k -> k

(* Types as errors show them. *)
let namer_of c =
  namer ~plain:true
    ~constr_of:(function
      | Var v -> Option.map (map_constr (zonk c)) (snd (state c v)) | _ -> None)
    ~shown:(shown c.env) ()

(* The variables of [ty] deeper than the current level, and those in their
   constraints, in the order they are met. *)
let quantified c ty =
  let found = ref [] in
  let rec see t =
    let var = function
      | Var v as t ->
          let level, k = state c v in
          if level > c.level && not (List.mem v !found) then (
            found := v :: !found;
            ignore (Option.map (map_constr see) k));
          t
      | t -> t
    in
    map_type var (zonk c t)
  in
  ignore (see ty);
  List.rev !found

let generalize ?marked c ty =
  let vars = quantified c ty in
  let gen t =
    let var = function
      | Var v as t ->
          Option.fold (List.find_index (( = ) v) vars) ~none:t ~some:(fun g -> Gen g)
      | t -> t
    in
    map_type var (zonk c t)
  in
  let constr v = Option.map (map_constr gen) (snd (state c v)) in
  let holds =
    List.concat
      (List.mapi
         (fun g v ->
           match Hashtbl.find_opt c.holds v with
           | Some ((lo, _), (hi, _)) -> [ (g, (lo, hi)) ]
           | None -> [])
         vars)
  in
  let marked = Option.map gen marked in
  { vars = Array.of_list (List.map constr vars); ty = gen ty; holds; told = None; marked }

(* Those a generic function is told, in the order of its scheme. *)
let told_vars c ty = List.filter (fun v -> told (snd (state c v))) (quantified c ty)

let substitute fresh ty = map_type (function Gen i -> fresh.(i) | t -> t) ty

(* The variable for a name's unknown in this check, at level 0 so that it is
   never generalized; bound to its type if a use fixed it. *)
let rec stand_in c u owner =
  match Hashtbl.find_opt c.stand_ins u with
  | Some t -> t
  | None ->
      let v = Dynarray.length c.table in
      let constr, fixed =
        match Ints.find u c.unknowns with
        | Open k -> (k, None)
        | Fixed (t, _) when c.opened <> Some u -> (None, Some t)
        | Fixed _ -> (None, None)
      in
      Dynarray.add_last c.table (Unbound (0, constr));
      Hashtbl.replace c.stand_ins u (Var v);
      Hashtbl.replace c.named v (u, owner);
      Option.iter (fun t -> Dynarray.set c.table v (Link (knowns c t))) fixed;
      Var v

and knowns c ty = map_type (function Unknown (u, owner) -> stand_in c u owner | t -> t) ty

(* [ty] must hold the literals from [low] to [high]. *)
let hold c ty (((lo, _) as low), ((hi, _) as high)) =
  match resolve c ty with
  | Var u ->
      let r =
        match Hashtbl.find_opt c.holds u with
        | Some ((((a, _) as l), ((b, _) as h))) ->
            ((if Z.lt lo a then low else l), if Z.gt hi b then high else h)
        | None -> (low, high)
      in
      Hashtbl.replace c.holds u r
  | Con (name, []) when Num.is_name name -> (
      match Num.of_name name with
      | Fixed f ->
          let min, max = Num.range f in
          if Z.lt lo min then raise (Unify (Outside (low, f)));
          if Z.gt hi max then raise (Unify (Outside (high, f)))
      | Int | Float -> ())
  | _ -> ()

let literal c ty n = hold c ty ((n, None), (n, None))

(* Fresh variables for [s]'s, holding what the literals of [from] need. *)
let fresh_vars ?from c (s : scheme) =
  let fresh = Array.map (fun constr -> fresh ?constr c) s.vars in
  (* A constraint's types are in the scheme's variables. *)
  Array.iter2
    (fun v k ->
      match (v, k) with
      | Var v, Some k ->
          let k = map_constr (fun t -> knowns c (substitute fresh t)) k in
          Dynarray.set c.table v (Unbound (c.level, Some k))
      | _ -> ())
    fresh s.vars;
  List.iter (fun (g, (lo, hi)) -> hold c fresh.(g) ((lo, from), (hi, from))) s.holds;
  fresh

let instantiate c (s : scheme) = knowns c (substitute (fresh_vars c s) s.ty)

(* The map that a named one that holds itself is. *)
let shape ?(marked = false) c n args =
  match Env.find_opt n c.env.types with
  | Some ({ shape = Some t; holds_itself = true; _ } as def) ->
      let t = if marked then marked_shape def t else t in
      Some (substitute (Array.of_list args) (current c.env t))
  | _ -> None

(* [ty] with all this check knows in it, a name's unknown as its variable. *)
let rec deep c ty =
  let known t =
    match resolve c t with
    | (Var _ | Gen _ | Unknown _ | Row_empty) as t -> t
    | t -> deep c t
  in
  map_type known ty

(* [t] with a row of its own for the rest of one. *)
let own_rows c = map_type (fun t -> if t = others then fresh c else t)

let rec mem_var c v ty =
  match resolve c ty with
  | Var u -> u = v
  | Con (_, args) -> List.exists (mem_var c v) args
  | Fun (ps, r, e) -> List.exists (mem_var c v) (e :: r :: ps)
  | Record row -> mem_var c v row
  | Row_extend (_, f, rest) -> mem_var c v f || mem_var c v rest
  | _ -> false

(* What else is asked of a variable, and what matches ask. *)
let asks = function Some (Asked (k, asks)) -> (k, asks) | k -> (k, [])

(* Does [v] occur in [ty]? Also lowers [ty]'s variables to [level]. *)
let rec occurs c v level ty =
  match resolve c ty with
  | Var u when u = v -> true
  | Var u ->
      let l, k = state c u in
      if l > level then (
        Dynarray.set c.table u (Unbound (level, k));
        (* What its constraint holds goes with it. *)
        let goes t =
          ignore (occurs c v level t);
          t
        in
        ignore (Option.map (map_constr goes) k));
      (* Nor can a type a match asks for hold the value's own. *)
      let within a = (not a.rest) && List.exists (occurs c v level) a.takes in
      List.exists within (snd (asks k))
  | Con (_, args) -> List.exists (occurs c v level) args
  | Fun (ps, r, e) -> List.exists (occurs c v level) (e :: r :: ps)
  | Record row -> occurs c v level row
  | Row_extend (_, f, rest) -> occurs c v level f || occurs c v level rest
  | _ -> false

(* Any other value keeps one of these types, which what uses it fixes... *)
let monomorphic c ty =
  List.iter (fun v -> ignore (occurs c (-1) c.level (Var v))) (told_vars c ty)

let json c = Con (type_key c.env "vastra.json/Json", [])

exception Unsatisfied

(* The type JSON has no form for, and why, if it takes saying. *)
exception Unwritable of t * string option

let with_asks k = function [] -> k | asks -> Some (Asked (k, asks))

(* Notes what [v] was, for [unify] to undo, and what is to be weighed now that
   more is known of it. *)
let put c v state =
  let before = Dynarray.get c.table v in
  c.trail <- (v, before) :: c.trail;
  (match (before, state) with
  | Unbound (_, Some (Asked (_, asks))), _ | _, Unbound (_, Some (Asked (_, asks))) ->
      c.weighing <- asks @ c.weighing
  | _ -> ());
  Dynarray.set c.table v state

(* Make [ty] meet constraint [k], constraining its variables where needed. *)
let rec satisfy c k ty =
  match resolve c ty with
  | Var u -> (
      let l, k' = state c u in
      let k, asked = asks (Some k) and k', asked' = asks k' in
      let asked = asked @ asked' in
      let set k = put c u (Unbound (l, with_asks k asked)) in
      match (k, k') with
      | None, k -> set k
      | Some k, None ->
          set (Some k);
          (match k with Child h -> ignore (occurs c u l h) | _ -> ())
      (* A child is no number, and only a String compares (an element holds
         functions). *)
      | Some (Child h), Some (Child h') ->
          set k;
          unify c h h'
      | Some (Child _), Some (Comparable | Encodable | Equatable)
      | Some (Comparable | Encodable | Equatable), Some (Child _) ->
          put c u (Unbound (l, with_asks None asked));
          put c u (Link str)
      | Some (Child _), _ | _, Some (Child _) -> raise Unsatisfied
      | Some k, Some k' -> set (Some (stronger k k')))
  | ty when (match k with Child _ -> true | _ -> false) -> child c k ty
  | ty when (match k with Asked _ -> true | _ -> false) ->
      Option.iter (fun k -> satisfy c k ty) (fst (asks (Some k)))
  | ty when k = Encodable || k = Equatable ->
      let meet = function
        | v, Con (_, [ _ ]) -> satisfy c k v
        | v, t -> unify c v t
      in
      List.iter meet (try needs c k [] ty with Unwritable _ -> raise Unsatisfied)
  (* Every number type is comparable; all but Float are integers. *)
  | Con (name, []) when Num.is_name name && not (k = Integer && name = "Float") -> ()
  | Con ("String", []) when k = Comparable -> ()
  | _ -> raise Unsatisfied

(* What each variable in [ty] must be for it to be [Equatable] or [Encodable]. JSON can
   write what a written type decodes, and a Json. [met]: the maps around that hold
   themselves. *)
and needs c k met ty =
  let go = needs c k met and refuse t why = raise (Unwritable (t, why)) in
  match (resolve c ty, k) with
  | (Var _ as v), _ -> [ (v, any (constr_name (Some k)) v) ]
  | Con (n, []), _ when Num.is_name n || n = "String" -> []
  | Record r, _ -> go r
  | Row_extend (_, t, rest), _ ->
      let here = go t in
      here @ go rest
  | Row_empty, _ -> []
  | Con (("macro/Maybe" | "macro/There" | "macro/Gone"), args), _ ->
      List.concat_map go args
  | Con (n, args), Equatable when (Env.find n c.env.types).equatable ->
      List.concat_map go args
  | t, Equatable -> refuse t None
  | Con ("Bool", []), _ -> []
  | Con (("Vector" | "Buffer" | "Option" | "macro/Errors"), args), _ ->
      List.concat_map go args
  | t, _ when t = json c -> []
  | (Con (n, args) as t), _ when itself c n ->
      let t = zonk c t in
      if List.mem t met then [] else needs c k (t :: met) (opened c n args)
  | (Con (n, _) as t), _ ->
      let d = Env.find n c.env.types in
      let ctor (name, fields) =
        let says why =
          refuse t (Some (Printf.sprintf "`%s` %s" (shown c.env name) why))
        in
        if fields <> [] then says "holds values"
        else if not (List.mem_assoc name d.words) then says "has no outside word"
      in
      if d.ctors = [] then refuse t None;
      List.iter ctor d.ctors;
      []
  | t, _ -> refuse t None

(* A child of html: an element of that html, a String, or a vector of
   children. *)
and child c k ty =
  match (resolve c ty, k) with
  | Con ("String", []), _ -> ()
  | Con (("Vector" | "Buffer"), [ a ]), _ -> satisfy c k a
  | (Con (n, _) as element), Child (Con (h, _) as html) when n = h -> unify c html element
  | _ -> raise Unsatisfied

(* [mismatch]: the error if [ty] does not meet [v]'s constraint. *)
and bind c v ty mismatch =
  (* Inference doesn't pass a buffer's promise on: a name or a parameter
     whose type is found is given a vector. *)
  let ty = match ty with Con ("Buffer", [ a ]) -> vector a | ty -> ty in
  let level, constr = state c v in
  if occurs c v level ty then raise (Unify (Occurs (v, ty)));
  (match constr with
  | Some k -> ( try satisfy c k ty with Unsatisfied -> raise (Unify mismatch))
  | None -> ());
  Option.iter (hold c ty) (Hashtbl.find_opt c.holds v);
  if c.checking.start >= 0 then Hashtbl.replace c.fixed v c.checking;
  put c v (Link ty)

and row_tail c row =
  match resolve c row with
  | Row_extend (_, _, rest) -> row_tail c rest
  | Var v -> Some v
  | _ -> None

(* Bring [key] to the front of [row]: its type and the rest. A row variable is
   extended with the key; [seen] collects passed keys for "did you mean".
   [unsure]: the row may lack the key. *)
and rewrite_row ?(unsure = false) c row key seen =
  match resolve c row with
  | Row_extend (k, f, rest) when k = key -> (f, rest)
  | Row_extend (k, f, rest) ->
      let found, rest = rewrite_row ~unsure c rest key (k :: seen) in
      (found, Row_extend (k, f, rest))
  | Var v ->
      let level, constr = state c v in
      let constr = fst (asks constr) in
      let f = fresh_at ?constr c level and rest = fresh_at ?constr c level in
      let f = if unsure then maybe f else f in
      if c.checking.start >= 0 then Hashtbl.replace c.fixed v c.checking;
      put c v (Link (Row_extend (key, f, rest)));
      (f, rest)
  | Row_empty when unsure -> (maybe gone, Row_empty)
  | Row_empty -> raise (Unify (Missing_key { key; available = List.rev seen }))
  | other -> raise (Unify (Mismatch (Row_empty, other)))

(* Two types found to be one share a variable from then on, known or not, so that a
   type written on a name reaches what a fallback fixed. A buffer's promise stays
   its own, and so does a name's unknown. *)
and unify c a b =
  unify_types c (resolve c a) (resolve c b);
  let rec last = function
    | Var v when not (Hashtbl.mem c.named v) -> (
        match Dynarray.get c.table v with Link (Var _ as t) -> last t | _ -> Some v)
    | _ -> None
  in
  match (last a, last b) with
  | Some x, Some y when x <> y && (resolve c a = resolve c b || zonk c a = zonk c b) ->
      put c x (Link (Var y))
  | _ -> ()

and unify_types c a b =
  match (a, b) with
  | Con ("macro/Maybe", [ v ]), Con ("macro/Maybe", [ w ]) -> unify c v w
  | Con ("macro/Maybe", [ v ]), t | t, Con ("macro/Maybe", [ v ]) -> unify c v (there t)
  | Var x, Var y when x = y -> ()
  (* The deeper variable goes, so that a name's unknown stays itself. *)
  | Var x, Var y when level_of c x < level_of c y -> bind c y a (Mismatch (a, b))
  | Var v, other -> bind c v other (Mismatch (a, b))
  | other, Var v -> bind c v other (Mismatch (a, b))
  | Row_empty, Row_empty -> ()
  (* A buffer is a vector that is never copied: to types, a vector. *)
  | Con (("Buffer" | "Vector"), [ x ]), Con (("Buffer" | "Vector"), [ y ]) ->
      inside (fun () -> unify c x y)
  | Con (n, xs), Con (m, ys) when n = m && List.length xs = List.length ys ->
      inside (fun () -> List.iter2 (unify c) xs ys)
  (* A named map that holds itself is its map, opened one step where it meets
     another type. Two such met again are taken as equal, so comparing
     them ends. *)
  | Con _, Con _ when List.mem (a, b) c.met -> ()
  | Con (n, xs), _ when itself c n ->
      (match b with Con (m, _) when itself c m -> c.met <- (a, b) :: c.met | _ -> ());
      opening a b (fun () -> unify c (opened c n xs) b)
  | _, Con (m, ys) when itself c m -> opening a b (fun () -> unify c a (opened c m ys))
  | Fun (pa, ra, ea), Fun (pb, rb, eb) ->
      if List.length pa <> List.length pb then
        raise (Unify (Arity { expected = List.length pa; found = List.length pb }));
      inside (fun () ->
          List.iter2 (unify c) pa pb;
          unify c ra rb);
      (* One that acts where a plain one is promised differs as a whole. *)
      (try unify c ea eb with Unify _ -> raise (Unify (Mismatch (a, b))))
  | Record ra, Record rb -> unify c ra rb
  | Row_extend (key, f, rest), _ ->
      let tail = row_tail c rest in
      let f', rest' = rewrite_row ~unsure:(may_lack c f) c b key [] in
      (* Leijen's side condition: binding our own tail would make the rows infinite. *)
      (match tail with
      | Some t
        when match Dynarray.get c.table t with Link _ -> true | Unbound _ -> false ->
          raise (Unify Recursive_row)
      | _ -> ());
      (try unify c f f' with Unify e -> raise (Unify (Key (key, f, f', e))));
      unify c rest rest'
  | Row_empty, Row_extend (key, f, rest) -> (
      match resolve c f with
      | Con ("macro/Maybe", [ v ]) ->
          unify c v gone;
          unify c a rest
      | _ -> raise (Unify (Extra_key key)))
  | _ -> raise (Unify (Mismatch (a, b)))

and may_lack c field =
  match resolve c field with Con ("macro/Maybe", _) -> true | _ -> false

(* A path of keys stops at a vector, a constructor or a function. *)
and inside f = try f () with Unify (Key _ as e) -> raise (Unify (Inside e))

and itself c n =
  match Env.find_opt n c.env.types with Some d -> d.holds_itself | None -> false

and opened ?marked c n args =
  Option.value (shape ?marked c n args) ~default:(Con (n, args))

(* Two types that differ as wholes are named as written. *)
and opening a b f = try f () with Unify (Mismatch _) -> raise (Unify (Mismatch (a, b)))

(* What a clause takes as a type of values. *)
let settled = each_any (fun _ a -> a)

(* Whether [v] can be [part], going by what else is asked of it. *)
let can_be c v part =
  let rec whole = function
    | Var _ | Gen _ -> int
    | Row_extend (k, t, rest) ->
        let rest = match rest with Var _ | Gen _ -> Row_empty | r -> whole r in
        Row_extend (k, whole t, rest)
    | Record (Var _ | Gen _) -> Record Row_empty
    | Record r -> Record (whole r)
    | Con (n, ts) -> Con (n, List.map whole ts)
    | Fun (ps, r, e) -> Fun (List.map whole ps, whole r, e)
    | t -> t
  in
  try
    (match (fst (asks (snd (state c v))), part) with
    | Some (Child (Con (h, _))), Con (n, _) ->
        if not (List.mem n [ h; "String"; "Vector"; "Buffer" ]) then raise Unsatisfied
    | Some k, _ -> satisfy c k (whole (settled part))
    | None, _ -> ());
    Option.iter (hold c (whole (settled part))) (Hashtbl.find_opt c.holds v);
    true
  with Unsatisfied | Unify _ -> false

(* What each part of [ty] not known yet must be for a clause that takes [take]
   to take a value of that type, if it can, and what the clause's own variables
   are then. A number not known yet is one already. *)
let fits c ty take =
  let met own = function
    | (Var v as part), Con (k, [ Var a ]) -> (
        match (List.assoc_opt k constraints, fst (asks (snd (state c v)))) with
        | Some k, Some k' when stronger k k' = k' ->
            let is = Option.value (List.assoc_opt a own) ~default:part in
            if is = part then Some (a, part) else None
        | _ -> None)
    | _ -> None
  in
  let one (unknown, own) u =
    match met own u with Some a -> (unknown, a :: own) | None -> (unknown @ [ u ], own)
  in
  let can = function Var v, t -> can_be c v t | _ -> true in
  let meets k t =
    match List.assoc_opt k constraints with
    | Some ((Equatable | Encodable) as k) -> (
        try Some (needs c k [] t) with Unwritable _ -> None)
    | _ -> meets k t
  in
  match fit ~meets ~shape:(shape c) (deep c ty) (deep c take) with
  | Some (unknown, own)
    when List.for_all can (unknown @ List.map (fun (v, t) -> (Var v, t)) own) ->
      Some (List.fold_left one ([], own) unknown)
  | _ -> None

let can_take c ty take = Option.map fst (fits c ty take)

(* What a variable that nothing fixed is: a number is an Int, unless each clause
   that can take the value asks for another; any other is what the first clause
   asks for. *)
let left_open c v k =
  let whole = each_any (fun k a -> if has_var a && k <> "same" then int else a) in
  let part a take =
    Option.bind (can_take c a.value take) (List.assoc_opt (Var v)) |> Option.map whole
  in
  let parts a = List.filter_map (part a) a.takes in
  match List.concat_map parts (snd (asks (Some k))) with
  | [] -> int
  | ts when number (Some k) && List.mem int ts -> int
  | t :: _ -> map_type (fun t -> if t = others then Row_empty else t) t

(* A type for the code that runs: a variable still open is what [left_open]
   says, unless a generic function is told it. *)
let rec as_written c t =
  map_type
    (function
      | Var v as ty -> (
          match Dynarray.get c.table v with
          | Unbound (_, Some k) when told (Some k) && not (List.mem v c.generic) ->
              as_written c (zonk c (left_open c v k))
          | _ -> ty)
      | ty -> ty)
    t

(* A type as running code finds it: known here, or told to a generic function
   around it. *)
let num c ty : Ast.num =
  match as_written c (zonk c ty) with
  | Con (name, []) when Num.is_name name -> Known (Num.of_name name)
  | Var v when List.mem v c.generic -> Hidden v
  | Var _ -> Known Int (* nothing asks what it is *)
  | t -> Other t

(* Only functions are generic over what they are told. One is told the types of
   these variables. *)
let generic c (fn : Ast.expr) ty =
  let vars = told_vars c ty in
  c.generic <- vars @ c.generic;
  if vars <> [] then fn.typed <- Generic (vars, zonk c ty)

(* Hold what a match asks to what is known of its value now: the clauses that
   can still take it, up to one that takes it whatever the rest of it is. The
   parts they go by keep the question; once one type is left, it is the
   value's, unless a clause for the rest can take it. Of an error of several
   types, each is asked. *)
let rec weigh c ask =
  match deep c ask.value with
  | Con ("macro/Errors", _) as t ->
      List.iter (fun value -> weigh c { ask with value }) (each_error t)
  | value -> weigh_one c ask value

and weigh_one c ask value =
  let takes = List.map (deep c) ask.takes in
  (* What the match goes by from around it is asked too. *)
  let around = ref [] in
  let note k a =
    if k = "same" then around := variables_in a @ !around;
    a
  in
  List.iter (fun t -> ignore (each_any note t)) takes;
  let held = variables_in value @ !around in
  let rec left = function
    | [] -> []
    | t :: rest -> (
        match can_take c value t with
        | Some [] -> [ (t, []) ]
        | Some parts -> (t, parts) :: left rest
        | None -> left rest)
  in
  let found = left takes in
  let now = List.map fst found in
  let same a =
    let takes' = List.map (deep c) a.takes in
    (a.rest, a.some) = (ask.rest, ask.some)
    && deep c a.value = value
    && (takes' = takes || takes' = now)
  in
  let keep asked v =
    let l, k = state c v in
    let k, asks = asks k in
    Dynarray.set c.table v
      (Unbound (l, with_asks k (asked @ List.filter (fun a -> not (same a)) asks)))
  in
  List.iter (keep []) held;
  match found with
  | [] when not ask.rest -> raise Unsatisfied
  | [] -> ()
  | [ (t, parts) ] when parts = [] || not ask.rest ->
      inside (fun () -> unify c value (settled t))
  | _ ->
      let ask = { ask with value; takes = now } in
      let all = held in
      let in_part (part, t) = variables_in part @ variables_in t in
      let met = List.concat_map in_part (List.concat_map snd found) in
      let by = List.filter (fun v -> List.mem v all) met in
      (* One function is generic over all of them. *)
      let level = List.fold_left (fun l v -> min l (level_of c v)) c.level by in
      List.iter (fun v -> ignore (occurs c (-1) level (Var v))) (all @ met);
      List.iter (keep [ ask ]) by;
      (* What each of them has at a part, the value has. *)
      List.iter
        (fun (v, t) ->
          let agrees (_, parts) = List.mem (v, t) parts in
          if (not ask.rest) && List.for_all agrees found then unify c v (own_rows c t))
        (snd (List.hd found))

let unify c a b =
  let trail = c.trail and weighing = c.weighing in
  c.trail <- [];
  c.weighing <- [];
  let rec weighed () =
    match c.weighing with
    | [] -> ()
    | ask :: rest ->
        c.weighing <- rest;
        weigh c ask;
        weighed ()
  in
  Fun.protect
    ~finally:(fun () ->
      c.trail <- trail;
      c.weighing <- weighing)
    (fun () ->
      unify c a b;
      try weighed ()
      with Unsatisfied ->
        List.iter (fun (v, before) -> Dynarray.set c.table v before) c.trail;
        raise (Unify (Mismatch (resolve c a, resolve c b))))

(* A type shown [s] as a sentence says it: a map {:a Int}, an (Option Int),
   a U8 (said "you"). *)
let kind s = function
  | Record _ -> "a map " ^ s
  | Fun _ -> "a function " ^ s
  | Con ("comparable", [ _ ]) -> "another number or String"
  | Con ("encodable", [ _ ]) -> "another value JSON can write"
  | Con ("equatable", [ _ ]) -> "another value that holds no function"
  | _ ->
      let first = if s.[0] = '(' then 1 else 0 in
      (if String.contains "aeioAEIO" s.[first] then "an " else "a ") ^ s

(* What a dotted name is on a map of the program's: its keys, read from [owner]. *)
let by_keys (func : Ast.expr) owner (path : Ast.expr) d =
  let key m (k : Ast.expr) =
    match k.kind with Str k -> Printf.sprintf "(:%s %s)" k m | _ -> m
  in
  let keys =
    match path.kind with Vector ks -> List.fold_left key owner ks | _ -> owner
  in
  let d = Diagnostic.note ("a map's key is read with its keyword: " ^ keys) d in
  if func.kind <> Var "vastra.js/read*" then d
  else Diagnostic.fix (Edit (func.span, fun _ -> Some keys)) d

(* A type as a sentence names it: a map, a function, a vector, a String. *)
let described n = function
  | Record _ | Row_extend _ -> "a map"
  | Fun _ -> "a function"
  | Con ("Vector", _) -> "a vector"
  | t -> kind (show_with n t) t

let is_task = function Con ("Task", _) -> true | _ -> false

(* The function a name of the program's is given, and whether the submission being
   checked gives it, set by the session. *)
let definition : (string -> (Ast.expr * bool) option) ref = ref (fun _ -> None)

let inferred : (checker -> Ast.expr -> Types.t) ref = ref (fun _ _ -> assert false)

(* Where in this submission the function [g] fixes the type of its argument [index], or
   of what is at [path] in it: a use of the parameter, or the type written on it. With
   [key], where it reads the last key of [path]. *)
let fixed_by c g index ~key path =
  match !definition g with
  | Some (({ kind = Fn l; _ } as f), true) -> (
      let c = checker ?platform:c.platform c.env in
      let rec go at ty path =
        match (ty, path) with
        | Var v, _ -> (
            match Dynarray.get c.table v with
            | Link t ->
                let here = Hashtbl.find_opt c.fixed v in
                go (if here = None then at else here) t path
            | Unbound _ -> at)
        | Record row, _ :: _ -> go at row path
        | Row_extend (k, _, _), [ last ] when k = last && key -> at
        | Row_extend (k, t, _), first :: path when k = first -> go at t path
        | Row_extend (_, _, rest), _ -> go at rest path
        | _ -> at
      in
      let p = List.nth l.params index in
      let written = Option.map (fun (t : Reader.node) -> t.span) p.written in
      (* It is checked again, and an error in it looks into no other. *)
      let known = !definition in
      definition := Fun.const None;
      let ty = try !inferred c (Ast.rename Fun.id ~unseen:true f) with _ -> unit in
      definition := known;
      match ty with
      | Fun (types, _, _) -> go written (List.nth types index) path
      | _ -> None)
  | _ -> None

let explain c error expected found span site =
  let n = namer_of c in
  let expected_at =
    match expected with Var v -> Hashtbl.find_opt c.fixed v | _ -> None
  in
  let a t = (if (Num.name t).[0] = 'I' then "an " else "a ") ^ Num.name t in
  (* The keys down to the difference, and the two types there. *)
  let rec dig path there = function
    | Key (k, a, b, e) -> dig (k :: path) (a, b) e
    | e -> (List.rev path, there, e)
  in
  let path, (expected, found), error = dig [] (expected, found) error in
  let expected_s, found_s =
    match error with
    | Inside _ -> differ n (zonk c expected) (zonk c found)
    | _ ->
        let e = show_with n (zonk c expected) in
        (e, show_with n (zonk c found))
  in
  let mismatch = Printf.sprintf "expected %s, found %s" expected_s found_s in
  (* Two versions of a type print alike. *)
  let rec names acc = function
    | Con (n, args) -> List.fold_left names (n :: acc) args
    | Fun (ps, r, _) -> List.fold_left names acc (r :: ps)
    | Record r -> names acc r
    | Row_extend (_, t, rest) -> names (names acc t) rest
    | _ -> acc
  in
  let theirs = names [] (zonk c found) in
  let versions =
    List.find_opt
      (fun n -> List.exists (fun m -> m <> n && shown c.env m = shown c.env n) theirs)
      (names [] (zonk c expected))
  in
  (* The headline says what the type is for, in the form as written;
     [restated] when it says what the context note would. *)
  let kind s t =
    match one_of n (zonk c t) with
    | Some ts -> String.concat " or " (List.map (fun t -> kind (show_with n t) t) ts)
    | None -> kind s (zonk c t)
  in
  let want, got = (kind expected_s expected, kind found_s found) in
  let headline, restated =
    match (versions, site) with
    | _ when path <> [] -> (mismatch, false)
    | Some v, _ ->
        let v = shown c.env v in
        (Printf.sprintf "this is a %s made before `%s` changed" v v, false)
    | _, Argument { func = Some g; origin = None; _ } when g <> "macro/later-dropping" ->
        (Printf.sprintf "`%s` takes %s, and this is %s" (shown c.env g) want got, false)
    | _, Condition (Some "cond") -> ("a cond's test is a Bool, and this is " ^ got, true)
    | _, (Condition (Some (("and" | "or") as m)) | Branches (Some (("and" | "or") as m)))
      ->
        (Printf.sprintf "`%s` takes Bools, and this is %s" m got, true)
    | _, Condition None -> ("an if's condition is a Bool, and this is " ^ got, true)
    | _, Condition (Some "match") ->
        ("a clause's condition is a Bool, and this is " ^ got, true)
    | _, Branches None ->
        (Printf.sprintf "this branch gives %s, and the other %s" got want, true)
    | _, No_else origin ->
        let form, last =
          if origin = Some "cond" then ("cond", "last [_ ...]") else ("if", "else")
        in
        (Printf.sprintf "this %s gives %s, and has no %s" form got last, false)
    | _, (Branches (Some "cond") | Clauses (None | Some "later")) ->
        (Printf.sprintf "this result is %s, and the one before %s" got want, true)
    | _, Platforms None ->
        (Printf.sprintf "this clause gives %s, and the :native one %s" got want, true)
    | _, Platforms (Some p) ->
        let here, there =
          if p = "js" then ("in JavaScript", "natively") else ("natively", "in JavaScript")
        in
        (Printf.sprintf "this gives %s %s, and nothing %s" got here there, false)
    | _, Element ->
        (Printf.sprintf "this element is %s, and the one before %s" got want, true)
    | _, Given_key k ->
        (Printf.sprintf ":%s takes %s, and this is %s" k want got, true)
    | _, Pattern ->
        ( Printf.sprintf "this pattern matches %s, and the value matched is %s" got want,
          true )
    | _ -> (mismatch, false)
  in
  let fixed_there =
    match (site, error) with
    | Argument { index; func = Some g; origin = None; _ }, Missing_key { key; _ } ->
        fixed_by c g index ~key:true (path @ [ key ])
    (* A match that takes several types has no one place. *)
    | Argument { index; func = Some g; origin = None; _ }, Mismatch _
      when one_of n (zonk c expected) = None ->
        fixed_by c g index ~key:false path
    | _ -> None
  in
  let where = String.concat " " (List.map (( ^ ) ":") path) in
  let at message =
    Diagnostic.make Type span
      (if path = [] then message else "at " ^ where ^ ": " ^ message)
  and note = Diagnostic.note in
  let both d = d |> note ("expected: " ^ expected_s) |> note ("found:    " ^ found_s) in
  let rekey old key = Diagnostic.fix (Edit (span, Diagnostic.rekey old key)) in
  let child t =
    match resolve c t with
    | Var v -> (
        match fst (asks (snd (state c v))) with Some (Child _) -> true | _ -> false)
    | _ -> false
  in
  let constrained t =
    match resolve c t with
    | Var v -> (
        match fst (asks (snd (state c v))) with
        | Some (Comparable | Encodable | Equatable) as k -> k
        | _ -> None)
    | _ -> None
  in
  let d =
    match error with
    | Mismatch (a, b) when child a <> child b ->
        let other = zonk c (if child a then b else a) in
        let rule = "a child of html is an element, a String, or a list of them" in
        let d =
          if child expected <> child found then
            at (rule ^ "; this has type " ^ show_with n other)
          else at mismatch |> note (rule ^ ", not " ^ show_with n other)
        in
        if match other with Record _ -> true | _ -> false then
          note "an element's attributes are a map written in place, right after its tag" d
        else d
    | Mismatch (a, b) when constrained a <> None || constrained b <> None -> (
        (* What a constraint allows, in words. *)
        let k, other =
          if constrained a <> None then (constrained a, b) else (constrained b, a)
        in
        let other = zonk c other in
        let who name =
          match site with Argument { func = Some g; _ } -> shown c.env g | _ -> name
        in
        match (k, other) with
        | Some Comparable, _ ->
            at
              (Printf.sprintf "`%s` compares numbers and Strings, and %s is neither"
                 (who "<") (described n other))
        | Some Encodable, _ ->
            let because =
              match needs c Encodable [] other with
              | _ -> []
              | exception Unwritable (t, why) ->
                  let held = "it holds " ^ described n (zonk c t) in
                  (if zonk c t = other then [] else [ held ]) @ Option.to_list why
            in
            at
              (Printf.sprintf "`%s` can't write %s as JSON%s" (who "json/encode")
                 (described n other)
                 (if because = [] then ""
                  else ", since " ^ String.concat ", and " because))
        | _, Fun _ -> at (Printf.sprintf "`%s` can't compare functions" (who "="))
        | _ ->
            at
              (Printf.sprintf "`%s` can't compare %s, since it holds a function" (who "=")
                 (described n other)))
    | Mismatch (a, b) ->
        let one_for_several =
          match (a, b) with Var _, Con ("macro/Errors", _) -> true | _ -> false
        in
        let a = show_with n (zonk c a) in
        let b = show_with n (zonk c b) in
        let d =
          if one_for_several then
            at headline
            |> note
                 "tell the error's types apart where its Result is matched, as (Err \
                  why::String)"
          else if a <> expected_s || b <> found_s then
            at headline |> note (a ^ " does not match " ^ b)
          else at headline
        in
        (* Only an element's messages can differ from a child's html's. *)
        if child expected <> child found then
          note "an element's children share its type of message" d
        else d
    | Arity { expected; found } -> (
        match site with
        | Argument { func = Some g; origin = None; _ } when path = [] ->
            at
              (Printf.sprintf "`%s` calls this with %s, and it takes %d" (shown c.env g)
                 (Diagnostic.plural expected "argument")
                 found)
        | _ ->
            at mismatch
            |> note
                 (Printf.sprintf "a function of %s does not match a function of %s"
                    (Diagnostic.plural expected "argument")
                    (Diagnostic.plural found "argument")))
    | Occurs _ -> at "this would need a type that contains itself"
    | Missing_key { key; available } -> (
        let headline =
          match site with
          | Argument { func = Some g; origin = None; _ } when path = [] ->
              let g = shown c.env g in
              Printf.sprintf "`%s` reads :%s, and this map has no :%s" g key key
          | _ -> "missing key :" ^ key
        in
        let d =
          if fixed_there = None then both (at headline)
          else
            let rec keys = function
              | Record r -> keys r
              | Row_extend (k, _, rest) -> (":" ^ k) :: keys rest
              | _ -> []
            in
            let has = String.concat ", " (keys (zonk c found)) in
            at headline
            |> Diagnostic.caption ("has " ^ if has = "" then "no keys" else has)
        in
        (* The typo is in what is underlined: a path's key, or else the map. *)
        match (Diagnostic.suggest key available, site) with
        | Some s, Changed_key _ -> Diagnostic.fix (Edit (span, fun _ -> Some (":" ^ s))) d
        | Some s, _ -> rekey s key d
        | None, _ -> d)
    | Extra_key key ->
        let d = both (at ("unexpected key :" ^ key)) in
        let known =
          match resolve c expected with
          | Record row when path = [] -> List.map fst (fields (zonk c row))
          | _ -> []
        in
        Option.fold (Diagnostic.suggest key known) ~none:d ~some:(fun s -> rekey key s d)
    | Recursive_row -> at mismatch |> note "these maps would need infinitely many keys"
    | Outside ((n, from), f) ->
        let lo, hi = Num.range f in
        let n = Z.to_string n in
        at
          (match from with
          | None -> Printf.sprintf "%s doesn't fit in %s" n (a (Fixed f))
          | Some g -> Printf.sprintf "`%s` needs a number type that holds %s" (shown c.env g) n)
        |> note (Printf.sprintf "%s holds %s to %s" (a (Fixed f)) (Z.to_string lo) (Z.to_string hi))
    | Inside _ | Key _ -> at headline
  in
  (* Two number types never mix: the conversions that would join them. Nothing
     converts a Float to a whole number. *)
  let rec innermost = function Inside e | Key (_, _, _, e) -> innermost e | e -> e in
  let d =
    match innermost error with
    | Mismatch (x, y) -> (
        match (zonk c x, zonk c y) with
        | Con (x, []), Con (y, []) when Num.is_name x && Num.is_name y && x <> y ->
            let x = Num.of_name x and y = Num.of_name y in
            let into t from =
              if from = Num.Float then [] else [ "to-" ^ String.lowercase_ascii (Num.name t) ]
            in
            note
              (Printf.sprintf "%s and %s don't mix: convert with %s" (a x) (a y)
                 (String.concat " or " (into x y @ into y x)))
              d
        | _ -> d)
    | _ -> d
  in
  let d =
    if versions = None then d
    else note "a value keeps the version of its type it was made with" d
  in
  let f = shown c.env in
  let context =
    match site with
    | Returned { origin = Some "later"; _ } ->
        "the clauses of later run as a handler does, so each gives Unit"
    | Argument { func = Some "macro/later-dropping"; _ } ->
        "its value would be dropped, so clauses take it: \
         @(later (http/get-text url) [(Ok text) ...] [(Err why) ...])"
    | Argument { origin = Some "@"; func = Some "task/succeed"; _ } ->
        "what the task gives, by the type written for it"
    | Argument { origin = Some m; _ } -> Printf.sprintf "in this use of `%s`" (f m)
    | Argument { index; func = Some g; _ } ->
        Printf.sprintf "in argument %d of `%s`" (index + 1) (f g)
    | Argument { index; _ } -> Printf.sprintf "in argument %d" (index + 1)
    | Callee (Some g) -> Printf.sprintf "`%s` is called as a function here" (f g)
    | Callee None -> "this is called as a function here"
    (* As written: cond, and, or and later are ifs and matches. *)
    | Condition (Some "cond") -> "each test of a cond must be a Bool"
    | (Condition (Some (("and" | "or") as m)) | Branches (Some (("and" | "or") as m))) ->
        Printf.sprintf "`%s` takes Bools" m
    | Branches (Some ("cond" as m)) | Clauses (Some ("later" as m)) ->
        Printf.sprintf "all results of a %s must have the same type" m
    | Condition (Some "match") -> "a clause's condition must be a Bool"
    | Condition (Some m) | Branches (Some m) | Clauses (Some m) ->
        Printf.sprintf "in this use of `%s`" (f m)
    | Condition None -> "the condition of an if must be a Bool"
    | Branches None -> "both branches of an if must have the same type"
    | No_else (Some "cond") ->
        "write that clause: only a cond that just acts goes without it"
    | No_else _ -> "write the else: only an if that just acts goes without it"
    | Platforms None -> "both clauses of a platform must have the same type"
    | Platforms (Some p) ->
        Printf.sprintf
          "a platform left out gives unit: write the :%s clause too, or end this one \
           with unit"
          (if p = "js" then "native" else "js")
    | Key_access k -> Printf.sprintf "(:%s m) needs a map with the key :%s" k k
    | Changed_key k -> Printf.sprintf "this path goes through :%s, so the map needs it" k
    | Given_key k -> Printf.sprintf "this goes to the optional key :%s" k
    | Path_step -> "a step like this goes into a vector, by index"
    | Path_index -> "this step is a vector's index, an Int"
    | Kept_element -> "a change inside a vector keeps its elements' type"
    | Kept_type (n, forms) ->
        Printf.sprintf "`%s` keeps its type: %s cannot change it" n forms
    | Awaited -> "@ goes before a task"
    | Returned { origin = Some m; _ } -> Printf.sprintf "in this use of `%s`" (f m)
    | Returned { index; func = Some g; _ } ->
        Printf.sprintf "what this function gives back, as argument %d of `%s`" (index + 1)
          (f g)
    | Returned { index; _ } ->
        Printf.sprintf "what this function gives back, as argument %d" (index + 1)
    | Element -> "all elements of a vector must have the same type"
    | Pattern -> "a pattern must match the type of the value being matched"
    | Clauses None -> "all results of a match must have the same type"
    | Recursion g -> Printf.sprintf "`%s` is used recursively with a different type" (f g)
    | Unquoted -> "~ inserts a Form, and ~@ inserts a [Form]"
    | Message -> "a file's handlers and views share one type of message"
    | View_html -> "a view in a page gives html"
    | View_pixels -> "a view in a window gives its pixels, a [U32]"
    | Written w | Gives w -> Printf.sprintf "as written: `%s`" w
    | Untold n ->
        Printf.sprintf "what `%s` gives is decoded by the type written on its name" (f n)
  in
  (* Where first, then why. *)
  let headed =
    match error with
    | Inside _ | Key _ -> true
    | Mismatch (a, b) -> child a = child b && constrained a = None && constrained b = None
    | _ -> false
  in
  (* Both ends of the conflict: where this check fixed the type expected,
     if elsewhere, each with what it is. *)
  let d =
    match expected_at with
    | Some (s : Reader.span)
      when headed
           && (s.stop <= span.start || s.start >= span.stop)
           &&
           match site with
           | Argument { func = Some _; origin = None; _ }
           | Branches _ | Clauses _ | Platforms None | Element ->
               true
           | _ -> false ->
        d |> Diagnostic.mark s want |> Diagnostic.caption got
    | _ -> (
        match (fixed_there, error) with
        | Some s, Missing_key { key; _ } -> Diagnostic.mark s ("reads :" ^ key) d
        | Some s, _ when headed ->
            let is t = if path = [] then t else where ^ " is " ^ t in
            d |> Diagnostic.mark s (is want) |> Diagnostic.caption (is got)
        | _ -> d)
  in
  let d = if restated && headed then d else { d with notes = context :: d.notes } in
  let d =
    match site with
    | Argument { func = Some "macro/later-dropping"; _ } ->
        { d with message = "`later` without clauses takes a task that gives Unit" }
    | _ -> d
  in
  let numbers, acting =
    match innermost error with
    | Mismatch (x, y) -> (
        match (zonk c x, zonk c y) with
        | Con (x, []), Con (y, []) -> (Num.is_name x && Num.is_name y && x <> y, None)
        | Fun (_, _, e), Fun (_, _, f) when e = plain && f = acts ->
            ( false,
              Some
                "a Fn changes nothing: the type of one that changes the file's names is \
                 written with Fn!" )
        | Fun (_, _, e), Fun (_, _, f) when e = acts && f = plain ->
            (false, Some "a Fn stays one where it is passed on: write Fn! in its type")
        | _ -> (false, None))
    | _ -> (false, None)
  in
  let d =
    match (site, error) with
    | Gives _, Mismatch (a, b) when is_task (zonk c b) && not (is_task (zonk c a)) ->
        let wanted = show_with n (zonk c a) in
        note (Printf.sprintf "a function that gives a task says so: (Task %s)" wanted) d
    | No_else _, Mismatch (_, b) when is_task (zonk c b) ->
        note "a task runs where @ is written before it" d
    | Pattern, Mismatch (a, b)
      when zonk c a = con "Float" && show_with n (zonk c b) = "integer" ->
        let decimal n = Some (Z.to_string (Z.of_string n) ^ ".0") in
        Diagnostic.fix (Edit (span, decimal)) d
    | _ -> d
  in
  let d = Option.fold acting ~none:d ~some:(fun why -> note why d) in
  (* The rule for :why. *)
  Diagnostic.why
    (match (error, site) with
    | _, Returned { origin = Some "later"; _ }
    | _, Argument { func = Some "macro/later-dropping"; _ } ->
        "later"
    | _, No_else _ -> "no-nil"
    | (Missing_key _ | Extra_key _ | Recursive_row), _ -> "keys"
    | Occurs _, _ -> "infinite-type"
    | Outside _, _ -> "number-fits"
    | Arity _, _ -> "arity"
    | _ when versions <> None -> "redefinition"
    | Mismatch (a, b), _ when child a <> child b || child expected <> child found ->
        "html"
    | Mismatch (a, b), _ when constrained a <> None || constrained b <> None ->
        let ks = [ constrained a; constrained b ] in
        if List.mem (Some Encodable) ks then "encoding" else "compare"
    | _, (Path_step | Path_index | Kept_element | Changed_key _ | Key_access _) -> "paths"
    | _, Kept_type _ -> "changing-type"
    | _, (Written _ | Gives _) -> "written-types"
    | _, Untold _ -> "decoding"
    | _, Unquoted -> "quasiquote"
    | _, Message -> "messages"
    | _, (View_html | View_pixels) -> "views"
    | _, Pattern -> "patterns"
    | _, Platforms _ -> "platform"
    | _ when numbers -> "number-types"
    | _ when acting <> None -> "acts"
    | _ -> "one-type")
    d

(* A function that walks maps holding more of themselves, as
   (map size (:replies c)), with no name written for them: the error points
   at the parameter and gives the name to write. [v] is in [ty]. *)
let walking c v ty site =
  let rec mentions t =
    match resolve c t with
    | Var u -> u = v
    | Con (_, ts) -> List.exists mentions ts
    | Fun (ps, r, _) -> List.exists mentions (r :: ps)
    | Record r -> mentions r
    | Row_extend (_, t, r) -> mentions t || mentions r
    | _ -> false
  in
  let map = resolve c ty in
  let rec key row =
    match resolve c row with
    | Row_extend (k, t, rest) -> if mentions t then Some (k, t) else key rest
    | _ -> None
  in
  let param =
    List.find_opt
      (fun (_, t) -> match resolve c t with Var u -> u = v | t -> t = map)
      c.bound
  in
  match (map, param) with
  | Record row, Some ((p : Ast.binding), _) when key row <> None ->
      let k, held = Option.get (key row) in
      let walker =
        match (site, c.place) with
        | Recursion g, _ | _, In_fn (Some g) -> Some (shown c.env g)
        | _ -> None
      in
      (* Whether the named map [s] is what the function walks. *)
      let fits s =
        let table = Dynarray.copy c.table and holds = Hashtbl.copy c.holds in
        let met = c.met in
        let fits =
          try
            Dynarray.set c.table v (Link (Con (s, [])));
            unify c (Con (s, [])) map;
            true
          with Unify _ -> false
        in
        Dynarray.truncate c.table (Dynarray.length table);
        Dynarray.iteri (Dynarray.set c.table) table;
        Hashtbl.reset c.holds;
        Hashtbl.iter (Hashtbl.replace c.holds) holds;
        c.met <- met;
        fits
      in
      let named =
        Env.fold
          (fun key (d : typedef) found ->
            let current = type_key c.env (List.hd (String.split_on_char ' ' key)) in
            if d.holds_itself && d.params = 0 && current = key then key :: found
            else found)
          c.env.types []
        |> List.filter fits |> List.map (shown c.env) |> List.sort compare
      in
      let on name = Printf.sprintf "[%s::%s]" p.name name in
      let fix =
        match named with
        | [ s ] -> "write the shape on the parameter: " ^ on s
        | _ :: _ ->
            "write one of them on the parameter: "
            ^ String.concat " or " (List.map on named)
        | [] ->
            let name =
              if String.length p.name < 2 then "Node"
              else String.concat "" (List.map String.capitalize_ascii
                                       (String.split_on_char '-' p.name))
            in
            let held =
              zonk c held
              |> map_type (function Var u when u = v -> Con (name, []) | t -> t)
            in
            Printf.sprintf
              "name the shape, with all its keys, and write it on the parameter:\n\
              \    (type %s {:%s %s ...})\n\
              \    (fn %s %s ...)"
              name k (show_with (namer_of c) held) (Option.value walker ~default:"f")
              (on name)
      in
      let goes =
        match walker with
        | Some w -> Printf.sprintf "each of its `:%s` goes back into `%s`" k w
        | None -> Printf.sprintf "each of its `:%s` is a map like it" k
      in
      let who = Option.fold walker ~none:"this function" ~some:(Printf.sprintf "`%s`") in
      Some
        (Diagnostic.make ~why:"infinite-type" Type p.name_span
           (who ^ " walks maps that hold more of themselves")
        |> Diagnostic.caption goes |> Diagnostic.note fix)
  | _ -> None

let unify_at c expected found span site =
  c.checking <- span;
  try unify c expected found
  with Unify e ->
    let walked = match e with Occurs (v, ty) -> walking c v ty site | _ -> None in
    Diagnostic.fail
      (match walked with Some d -> d | None -> explain c e expected found span site)

(* A name that begins a group of names (task for task/map) lists the group. *)
let unknown ?(otherwise = Fun.id) env phase what name span candidates =
  let dict = [ "empty"; "insert"; "get"; "count"; "entries" ] in
  if name = "Dict" || List.exists (fun n -> name = "dict/" ^ n) dict then
    Diagnostic.fail
      (Diagnostic.make ~why:"maps" phase span "there are no dictionaries in this language"
      |> Diagnostic.note
           "use frequencies to count, or a vector of maps: [{:key \"ana\" :value 30}]");
  let theirs n = String.contains n '\001' (* a macro's own *) in
  let candidates = List.filter (Fun.negate theirs) candidates in
  let name = shown env name and candidates = List.map (shown env) candidates in
  let d = Diagnostic.make ~why:"unknown-name" phase span
            (Printf.sprintf "unknown %s `%s`" what name) in
  let group = List.filter (String.starts_with ~prefix:(name ^ "/")) candidates in
  (* A name written without its module's. *)
  let near =
    match List.filter (String.ends_with ~suffix:("/" ^ name)) candidates with
    | [ whole ] when group = [] -> Some whole
    | _ -> Diagnostic.suggest name candidates
  in
  let d =
    match near with
    | Some s -> Diagnostic.fix (Edit (span, Diagnostic.rename name s)) d
    | None -> otherwise d
  in
  let shown = List.filteri (fun i _ -> i < 8) group in
  let more = List.length group - List.length shown in
  Diagnostic.fail
    (if group = [] then d
     else
       Diagnostic.note
         (Printf.sprintf "names starting with %s/: %s%s" name (String.concat ", " shown)
            (if more > 0 then Printf.sprintf ", and %d more" more else ""))
         d)

let unknown_name env name span locals =
  if name = "task/all" then
    Diagnostic.fail
      (Diagnostic.make ~why:"unknown-name" Name span
         "`task/all` is written `task/one-by-one`"
      |> Diagnostic.note "it runs each task after the one before it ends"
      |> Diagnostic.note
           "task/concurrent starts them all at once, and they wait together");
  if String.starts_with ~prefix:"^" name then
    Diagnostic.fail
      (Diagnostic.make ~why:"parallel" Name span
         (Printf.sprintf "`%s` has no parallel version"
            (String.sub name 1 (String.length name - 1))));
  unknown env Name "name" name span (locals @ List.map fst (Env.bindings env.vars))

let unknown_constructor env name span =
  unknown env Name "constructor" name span (List.map fst (Env.bindings env.ctors))

(* The file's messages, which [message] must be; the first that is fully
   known fixes them. *)
let messages c message span =
  match c.messages with
  | Some m -> unify_at c (knowns c m) message span Message
  | None ->
      let rec known = function
        | Var _ | Gen _ -> false
        | Con (_, ts) -> List.for_all known ts
        | Fun (ps, r, _) -> List.for_all known (r :: ps)
        | Record r -> known r
        | Row_extend (_, t, r) -> known t && known r
        | Row_empty | Unknown _ -> true
      in
      let t = zonk c message in
      if known t then c.messages <- Some t

(* [ty] with each unknown its uses fixed replaced by its type. *)
let rec resolved (env : env) ty =
  map_type
    (function
      | Unknown (u, _) as t -> (
          match Ints.find u env.unknowns with
          | Fixed (t, _) -> resolved env t
          | Open _ -> t)
      | t -> t)
    ty

(* The keys to each vector and map that a value of type [ty], resolved, holds by
   keys; [inside] are the named types it is in, as one may hold itself. *)
let rec keys ?(inside = []) env ty =
  let under (k, t) = List.map (List.cons k) (keys ~inside env t) in
  match ty with
  | Record row -> [] :: List.concat_map under (Types.fields row)
  | Con (n, args) when not (List.mem n inside) -> (
      match Env.find_opt n env.types with
      | Some { shape = Some t; _ } ->
          keys ~inside:(n :: inside) env (Types.given args (current env t))
      | _ -> [ [] ])
  | _ -> [ [] ]

(* A line's value is used, or it is Unit: a value dropped may hold a failure. *)
let dropped c (span : Reader.span) ty what =
  let fail message note =
    Diagnostic.fail
      (Diagnostic.make ~why:"body-lines" Type span message |> Diagnostic.note note)
  in
  match zonk c ty with
  | Con ("Task", _) ->
      fail (what ^ " gives a task it doesn't run")
        "a task runs where @ is written before it"
  | t when Types.holds_result t ->
      fail
        (Printf.sprintf "%s gives %s, which may hold a failure, and nothing takes it" what
           (show_with (namer_of c) t))
        "take it with match or with, or drop it on purpose with (let _ ...)"
  | _ -> ()

(* What a call that acts does, or a function given to one, for an error:
   `hit` changes `score`. *)
let doing c (e : Ast.expr) =
  let seen = Hashtbl.create 8 in
  let says who what =
    Option.fold who ~none:"this" ~some:(fun f -> "`" ^ shown c.env f ^ "`") ^ " " ^ what
  in
  let acting f =
    match Env.find_opt f c.env.vars with
    | Some { ty = Fun (_, _, e); _ } -> resolve c e = acts
    | _ -> false
  in
  let rec go who (e : Ast.expr) =
    match e.kind with
    | Change { target = { kind = Var n; _ }; _ } ->
        Some (says who ("changes `" ^ shown c.env n ^ "`"))
    | Send _ -> Some (says who "sends a message")
    | Var f when acting f && not (Hashtbl.mem seen f) -> (
        Hashtbl.add seen f ();
        let who = if who = None then Some f else who in
        match !definition f with
        | None when f = "stop" -> Some (says who "stops a task")
        | value -> Option.bind value (fun (f, _) -> go who f))
    | _ -> List.find_map (go who) (Ast.children e)
  in
  let called =
    match e.kind with
    | Var f -> Some f
    | Call { func = { kind = Var f; _ }; _ }
      when acting f || not (Env.mem f c.env.vars) ->
        Some f
    | _ -> None
  in
  Option.value (go None e) ~default:(says called "changes the file's names")

let condition_only =
  { why = "matching-types"; only = "a condition only asks"; note = Analyze.only_asks }

let together =
  {
    why = "parallel";
    only = "the bindings of par/let run together";
    note = "make the change before the par/let, or in its body";
  }

(* A call or a change where only reading is allowed. *)
let read_only c quiet (e : Ast.expr) =
  let fail why message note =
    Diagnostic.fail (Diagnostic.make ~why Type e.span message |> Diagnostic.note note)
  in
  match (quiet, c.place) with
  | Some { why; only; note }, _ -> fail why (doing c e ^ ", and " ^ only) note
  | None, Macro_body ->
      fail "quasiquote" "a macro cannot change the file's names"
        "a macro runs while code is read, before the program does"
  | None, View_body ->
      fail "views" (doing c e ^ ", and a view only reads")
        "it is drawn after every change, so a change in it would set itself off again; \
         a button in it sends a message, and a handler makes the change"
  | None, (Top | In_fn _) -> ()

(* Refuses a function that acts, given to one, [by], whose type takes a Fn. *)
let changes_nothing c param (arg : Ast.expr) found by =
  let acts_as t = match resolve c t with Fun (_, _, e) -> resolve c e | _ -> plain in
  match resolve c param with
  | Fun (_, _, e) when resolve c e = plain && acts_as found = acts ->
      let by = Option.fold by ~none:"this" ~some:(fun f -> "`" ^ shown c.env f ^ "`") in
      Diagnostic.fail
        (Diagnostic.make ~why:"acts" Type arg.span
           (Printf.sprintf "%s, and %s takes a function that changes nothing"
              (doing c arg) by))
  | _ -> ()

(* A set!, an update! or a send: the function it is in acts. *)
let changes_names c e =
  read_only c c.quiet e;
  unify c c.acts acts

(* [check] told whether any of [actions] acts, once this form is checked, or the last
   one where that is unknown until then: that of a function used above its definition. *)
let decided c actions check =
  let rec known ~last env =
    let actions = List.map (fun a -> resolved env (zonk c a)) actions in
    let unknown = function Unknown _ -> true | _ -> false in
    let acts = List.mem acts actions in
    if acts || last || not (List.exists unknown actions) then check env acts
    else c.undecided <- known ~last:true :: c.undecided
  in
  c.last <- known ~last:false :: c.last

(* At the end of a function: if a call in it acts, so does the function; otherwise it
   acts when the functions its calls act through do. Where only reading is allowed, a
   call that may act is held to not. *)
let settle c =
  let calls = List.rev c.calls and params = c.params in
  let does (k : call) = resolve c k.action = acts in
  let only_reads = c.place = View_body || c.place = Macro_body in
  List.iter
    (fun (k : call) ->
      if k.quiet <> None || only_reads then
        if does k then read_only c k.quiet k.made else unify c k.action plain)
    calls;
  if List.exists does calls then unify c c.acts acts;
  if resolve c c.acts <> acts then
    List.iter
      (fun k -> if resolve c k.action <> plain then unify c k.action c.acts)
      calls;
  let given v = List.exists (fun (_, (s : scheme)) -> mem_var c v s.ty) params in
  let found k env : Ast.acting =
    match resolved env (zonk c k.action) with
    | Var v when not (given v) -> Never
    | Var _ | Unknown _ -> When_given
    | t -> if t = acts then Always else Never
  in
  List.iter
    (fun (k : call) ->
      let mark env = k.made.acts := max (found k env) !(k.made.acts) in
      c.last <- mark :: c.last;
      let line ty =
        decided c [ k.action ] (fun env _ ->
            dropped c k.made.span (resolved env (zonk c ty)) "this line";
            if found k env = Never then Analyze.nothing k.made.span)
      in
      Option.iter line k.line)
    calls

(* A function that changes nothing sees no change, so it reads no name that changes.
   One that waits runs where a handler's lines do, and may. *)
let reads c name span =
  let readers = c.readers in
  decided c
    (List.map (fun r -> r.does) readers)
    (fun _ acts ->
      if not (acts || List.exists (fun r -> r.waits) readers) then
        let reader = Option.get (List.hd (List.rev readers)).named in
        Diagnostic.fail
          (Diagnostic.make ~why:"plain-reads-change" Type span
             (Printf.sprintf "`%s` changes %s: take it as a parameter" (shown c.env name)
                (Env.find name c.env.changing))
          |> Diagnostic.note
               (Printf.sprintf
                  "`%s` changes nothing, so it sees no change: handlers read the names \
                   that change, and so do functions that change one or wait with @"
                  (shown c.env reader))))

(* [t], the type of [e] as written, without its marks, which are kept for what [e] is
   called with or changed to. *)
let without_marks c e t =
  let plain = unmarked t in
  if plain <> t then c.marks <- (e, t) :: c.marks;
  plain

let lookup c (e : Ast.expr) name =
  let span = e.span in
  (* A generic name is told the number types it is used at; a function's own
     name, inside it, those it was told. *)
  let use told ty =
    if told <> [] then e.typed <- Use (told, as_written c (zonk c ty))
  in
  let generic (s : scheme) =
    let fresh = fresh_vars ~from:name c s in
    let told = List.filteri (fun i _ -> told s.vars.(i)) (Array.to_list fresh) in
    let ty = knowns c (substitute fresh s.ty) in
    later c (fun () -> use (List.map (num c) told) ty);
    Option.iter
      (fun (g, otherwise) ->
        c.telling <- (fresh.(g), knowns c (substitute fresh otherwise), e) :: c.telling)
      s.told;
    let marks t = c.marks <- (e, knowns c (substitute fresh t)) :: c.marks in
    Option.iter marks s.marked;
    ty
  in
  match List.assoc_opt name c.locals with
  | Some s when Option.fold c.self ~none:false ~some:(( == ) s) ->
      later c (fun () ->
          use (List.map (fun v -> Ast.Hidden v) (told_vars c s.ty)) s.ty);
      s.ty
  | Some s ->
      generic s
  | None when Env.mem name c.env.suspended ->
      let cause = Env.find name c.env.suspended in
      Diagnostic.fail
        (Diagnostic.make ~why:"redefinition" Name span
           (Printf.sprintf
              "`%s` cannot be used here: it depends on `%s`, which was just redefined \
               with a new type"
              (shown c.env name) (shown c.env cause))
        |> Diagnostic.note
             (Printf.sprintf
                "redefine `%s` in this submission too, or use it in the next one"
                (shown c.env name)))
  | None -> (
      match Env.find_opt name c.env.vars with
      | Some s ->
          if c.readers <> [] && Env.mem name c.env.changing then reads c name span;
          generic s
      | None -> (
          let compared = e.origin = Some "match" in
          try unknown_name c.env name span (List.map fst c.locals)
          with Diagnostic.Error d when compared ->
            Diagnostic.fail
              (Diagnostic.note
                 "a name alone compares with what it holds: _ takes whatever is left, \
                  and a let before the match names the value"
                 d)))

(* [ty] with [change] of whether each function in it acts. One is [given] when it is
   what another takes; those it is given in turn stay as they are. *)
let rec kinds c change ?(given = false) ty =
  let go = kinds c change ~given in
  match resolve c ty with
  | Fun (params, ret, action) ->
      let params =
        if given then params else List.map (kinds c change ~given:true) params
      in
      Fun (params, go ret, change ~given (resolve c action))
  | Con ((("Vector" | "Buffer" | "Option" | "Result" | "Task") as n), ts) ->
      Con (n, List.map go ts)
  | Record row -> Record (go row)
  | Row_extend (key, t, rest) -> Row_extend (key, go t, go rest)
  | _ -> ty

(* The type of a value of type [ty] where it is used: a Fn in it goes where a Fn! does,
   since values don't change, and where it takes a Fn! it may be given a Fn. *)
let either_kind c ty =
  let found = ref false in
  let change ~given action =
    let either = action = if given then acts else plain in
    found := !found || either;
    if either then fresh c else action
  in
  let either = kinds c change ty in
  if !found then either else ty

(* A function that a definition of type [ty] holds or gives, and nothing made act,
   changes nothing. One that acts when what it takes does shares its variable. *)
let settle_kinds c ty =
  let own = ref [] in
  let note ~given action =
    (match action with Var v when not given -> own := v :: !own | _ -> ());
    action
  in
  ignore (kinds c note ty);
  let all = variables_in (deep c ty) and free = quantified c ty in
  let times v vs = List.length (List.filter (( = ) v) vs) in
  List.iter
    (fun v -> if List.mem v free && times v all = times v !own then unify c (Var v) plain)
    (List.sort_uniq compare !own)

let with_locals c bindings f =
  let saved = c.locals in
  c.locals <- List.rev_append bindings c.locals;
  let result = f () in
  c.locals <- saved;
  result

let constructs c name = Env.find_opt name c.env.ctors

let fields_of ~marked def ctor =
  match List.assoc_opt ctor def.marked with
  | Some fields when marked -> fields
  | _ -> List.assoc ctor def.ctors

(* A constructor's field types and result type, with fresh type parameters. *)
let constructor ?(marked = false) c name span =
  match Env.find_opt name c.env.ctors with
  | None -> unknown_constructor c.env name span
  | Some ty ->
      let def = Env.find ty c.env.types in
      let params = Array.init def.params (fun _ -> fresh c) in
      ( List.map (substitute params) (fields_of ~marked def name),
        Con (ty, Array.to_list params) )

let rec infer_pattern c binds (p : Ast.pattern) =
  match p.pat with
  | PWild | PVar _ ->
      let t = fresh c in
      List.iter (fun n -> binds := (n, mono t) :: !binds) (Ast.names p);
      c.matched <- (p, t) :: c.matched;
      t
  | PInt n ->
      let hex = match p.written with Some { form = Hex _; _ } -> true | _ -> false in
      let t = fresh ~constr:(if hex then Integer else Number) c in
      literal c t n;
      t
  | PFloat _ -> con "Float"
  | PStr _ -> str
  | PBool _ -> bool
  | PCtor (name, args) ->
      let fields, result = constructor c name p.pat_span in
      (if List.length fields <> List.length args then
         let n = shown c.env name in
         let d =
           Diagnostic.make ~why:"arity" Type p.pat_span
             (Printf.sprintf "`%s` has %s, but the pattern gives %d" n
                (Diagnostic.plural (List.length fields) "field")
                (List.length args))
         in
         let its_type = args = [] && Env.mem (type_key c.env name) c.env.types in
         let named = "it is a constructor here: any value of the type is v::" ^ n in
         Diagnostic.fail (if its_type then Diagnostic.note named d else d));
      List.iter2
        (fun field (arg : Ast.pattern) ->
          unify_at c field (infer_pattern c binds arg) arg.pat_span Pattern)
        fields args;
      result
  | PVector items ->
      let elem = fresh c in
      List.iter
        (fun (i : Ast.pattern) ->
          unify_at c elem (infer_pattern c binds i) i.pat_span Element)
        items;
      vector elem
  | PMap { parts; others } ->
      let part (k, p) rest = Row_extend (k, infer_pattern c binds p, rest) in
      Record (List.fold_right part parts (if others then fresh c else Row_empty))

let signature env key =
  if key = "true" || key = "false" then Some [ ("true", 0); ("false", 0) ]
  else
    Option.map
      (fun ty ->
        List.map
          (fun (k, fields) -> (k, List.length fields))
          (Env.find ty env.types).ctors)
      (Env.find_opt key env.ctors)

let rec replace_all old updated text =
  Option.fold (Diagnostic.replace_word old updated text) ~none:text
    ~some:(replace_all old updated)

(* The value written as a key's type in a map, its default, and its type. *)
let default env key (v : Reader.node) =
  let fail message note =
    Diagnostic.fail
      (Diagnostic.make ~why:"defaults" Type v.span message |> Diagnostic.note note)
  in
  let simple () =
    fail "a key's default is a simple value"
      "text, a number, true or false, or a value of an enum that holds nothing"
  in
  match v.form with
  | Str s -> Some (Text s, str)
  | Int n | Hex n -> Some (Whole n, int)
  | Float f -> Some (Decimal f, float)
  | Bool b -> Some (Truth b, bool)
  | Symbol k when Env.mem k env.ctors -> (
      let type_ = Env.find k env.ctors in
      let def = Env.find type_ env.types in
      match List.assoc k def.ctors with
      | [] when def.params = 0 -> Some (One k, Con (type_, []))
      | [] ->
          fail
            (Printf.sprintf "%s doesn't say what :%s holds" (shown env k) key)
            (Printf.sprintf ":%s? and a type are for a key that may be missing" key)
      | _ -> simple ())
  | List ({ form = Symbol k; _ } :: _) when Env.mem k env.ctors -> simple ()
  | Vector [] ->
      fail
        (Printf.sprintf "[] doesn't say what :%s holds" key)
        (Printf.sprintf
           "write its type, as :%s [String], or :%s? [String] if it may be missing" key
           key)
  | _ -> None

(* The defaults that [node], a type's map, gives its keys. *)
let given_in env (node : Reader.node) =
  let one ((k : Reader.node), v) =
    match k.form with
    | Keyword key when Analyze.optional_key key = None ->
        Option.map (fun (value, _) -> (0, key, value)) (default env key v)
    | _ -> None
  in
  match node.form with Map kvs -> List.filter_map one kvs | _ -> []

(* The maps in the type being defined, [key]: how many so far, and the defaults in
   them. *)
type maps = {
  key : string;
  mutable count : int;
  mutable given : (int * string * Types.default) list;
}

(* Type syntax: Int, [a], (Fn a b c), {:key T}. [var] resolves a lowercase name.
   Fn! acts. One [given] to another function may be of either kind, and what takes it
   acts when it does, sharing its variable, unless it runs it [later]; a plain Fn
   given takes no action. [error] makes a Result's error, where it can be left out.
   [maps]: in a type, whose maps give keys a default. *)
let rec parse_type ?(given = false) ?(taken = ref false) ?(later = false)
    ?error ?maps env var (node : Reader.node) =
  let parse_type ?(given = given) ?(taken = taken) =
    parse_type ~given ~taken ~later ?error ?maps env var
  in
  let fail message =
    Diagnostic.fail (Diagnostic.make ~why:"written-types" Syntax node.span message)
  in
  let named name args =
    let key = type_key env name in
    match Env.find_opt key env.types with
    | None ->
        unknown env Name "type" name node.span (List.map fst (Env.bindings env.types))
    | Some _ when key = "Vector" ->
        let inside = if args = [] then [ "Int" ] else List.map Reader.to_source args in
        fail (Printf.sprintf "a vector's type is written [%s]" (String.concat " " inside))
    | Some _ when key = "Result" && List.length args = 1 -> (
        let value = List.hd args in
        match error with
        | Some error -> Con (key, [ parse_type value; error () ])
        | None ->
            Diagnostic.fail
              (Diagnostic.make ~why:"written-types" Type node.span
                 "this Result doesn't say its error"
              |> Diagnostic.note
                   (Printf.sprintf
                      "inside a type it is written, after the value, as in (Result %s \
                       String): only after a :: does the code say it"
                      (Reader.to_source value))))
    | Some def when def.params <> List.length args ->
        Diagnostic.fail
          (Diagnostic.make ~why:"arity" Type node.span
             (Printf.sprintf "`%s` expects %s, but was given %d" (shown env name)
                (Diagnostic.plural def.params "type argument")
                (List.length args)))
    | Some ({ shape = Some t; holds_itself = false; _ } as def) ->
        let args = Util.map_in_order (fun a -> parse_type a) args in
        substitute (Array.of_list args) (current env (marked_shape def t))
    | Some def ->
        let t = Con (key, Util.map_in_order (fun a -> parse_type a) args) in
        if def.holds_itself && defaults 0 def <> [] then mark key 0 t else t
  in
  match node.form with
  | Vector [ a ] -> vector (parse_type a)
  | Vector _ -> fail "a vector's type has one type in it, as in [Int]"
  | Symbol ("Fn" | "Fn!") | List [ { form = Symbol ("Fn" | "Fn!"); _ } ] ->
      fail "a function's type says what it takes and then what it gives, as (Fn Int Int)"
  | List ({ form = Symbol (("Fn" | "Fn!") as fn); span; _ } :: parts) ->
      let result = List.nth parts (List.length parts - 1) in
      let params = List.filter (( != ) result) parts in
      (* Whether it takes a Fn!, or the function that gives it does. *)
      let its = ref (!taken && not given) in
      let params = Util.map_in_order (parse_type ~given:(not given) ~taken:its) params in
      let either () = var "Fn!" span in
      let action =
        match fn with
        | "Fn!" when given ->
            taken := true;
            either ()
        | "Fn!" -> acts
        | _ -> if !its && not (given || later) then either () else plain
      in
      Fun (params, parse_type ~taken:(if given then taken else its) result, action)
  | List ({ form = Symbol (("->" | "->!" | "->?") as arrow); span; _ } :: _) ->
      let fn = if arrow = "->!" || (arrow = "->?" && given) then "Fn!" else "Fn" in
      let others text =
        replace_all "->" "Fn" text
        |> replace_all "->!" "Fn!" |> replace_all "->?" "Fn!"
      in
      let fix text = Option.map others (Diagnostic.replace_word arrow fn text) in
      Diagnostic.fail
        (Diagnostic.make ~why:"written-types" Syntax span
           (Printf.sprintf "a function's type is written with %s" fn)
        |> Diagnostic.note "-> passes a value along, and is no part of a type"
        |> Diagnostic.fix (Edit (node.span, fix)))
  | Symbol name when Analyze.is_upper name -> named name []
  | Symbol name -> var name node.span
  | List ({ form = Symbol name; _ } :: args) when Analyze.is_upper name -> named name args
  | Map entries ->
      let seen = Hashtbl.create 8 in
      let i = Option.fold maps ~none:0 ~some:(fun m -> m.count) in
      Option.iter (fun m -> m.count <- i + 1) maps;
      let field ((k : Reader.node), v) =
        match k.form with
        | Keyword key ->
            let name = Option.value (Analyze.optional_key key) ~default:key in
            let key, ty =
              match (Analyze.optional_key key, default env name v, maps) with
              | Some name, _, _ when name = "" || Analyze.optional_key name <> None ->
                  fail "an optional key needs a name followed by one ?"
              | Some name, Some _, _ ->
                  Diagnostic.fail
                    (Diagnostic.make ~why:"defaults" Type k.span
                       (Printf.sprintf ":%s has a default, so it is never missing" name)
                    |> Diagnostic.note "? is for a key that is an Option"
                    |> Diagnostic.fix (Edit (k.span, fun _ -> Some (":" ^ name))))
              | Some name, None, _ -> (name, Con ("Option", [ parse_type v ]))
              | None, Some (value, ty), Some m ->
                  m.given <- (i, key, value) :: m.given;
                  (key, ty)
              | None, Some _, None ->
                  Diagnostic.fail
                    (Diagnostic.make ~why:"defaults" Type v.span
                       "a value is a key's default only in a type"
                    |> Diagnostic.note
                         (Printf.sprintf
                            "name the map, as in (type Options {:%s %s}), and write the \
                             name here"
                            key (Reader.to_source v)))
              | None, None, _ -> (key, parse_type v)
            in
            if Hashtbl.mem seen key then fail ("duplicate key :" ^ key);
            Hashtbl.add seen key ();
            (key, ty)
        | _ -> fail "record type keys must be keywords"
      in
      (* {:k T | r}: these keys, and maybe others (r), as types are printed. *)
      let entries, tail =
        match List.rev entries with
        | ({ form = Symbol "|"; _ }, { form = Symbol r; span; _ }) :: rest ->
            (List.rev rest, var r span)
        | _ -> (entries, Row_empty)
      in
      let fields = Util.map_in_order field entries in
      let map =
        Record (List.fold_right (fun (k, t) rest -> Row_extend (k, t, rest)) fields tail)
      in
      let marked m =
        if List.exists (fun (j, _, _) -> i = j) m.given then mark m.key i map else map
      in
      Option.fold maps ~none:map ~some:marked
  | _ -> fail "expected a type here"

(* A written type: each _ in it is a type of its own, which inference finds,
   and number or the like one type of those that can do what it says. [vars] gets
   what each word stands for. *)
let written_type ?given ?(vars = Hashtbl.create 2) c (w : Reader.node) =
  let missing v span =
    let otherwise d =
      let part = String.length v = 1 && w.span <> span in
      (if part then Diagnostic.fix (Edit (span, fun _ -> Some "_")) d else d)
      |> Diagnostic.note
           "a type is written with types that exist, and _ for a part left open"
    in
    unknown ~otherwise c.env Name "type" v span
      (List.map fst constraints @ List.map fst (Env.bindings c.env.types))
  in
  let var v span =
    match (Hashtbl.find_opt vars v, List.assoc_opt v constraints) with
    | Some t, _ -> t
    | None, None when v = "_" -> fresh c
    | None, None when v <> "Fn!" -> missing v span
    | None, constr ->
        let t = fresh ?constr c in
        Hashtbl.add vars v t;
        t
  in
  parse_type ?given ~error:(fun () -> fresh c) c.env var w

(* Data from outside, decoded by the type written on a name: Json, or a
   JavaScript value. What it is called in errors, if it is one. *)
let outside c ty =
  let ty = resolve c ty in
  if ty = json c then Some "JSON"
  else if ty = Con (type_key c.env "vastra.js/Value", []) then Some "a JavaScript value"
  else None

(* The variables of [ty], those whose type is known too. *)
let shared c ty =
  let found = ref [] in
  let rec see = function
    | Var v as t ->
        found := v :: !found;
        (match Dynarray.get c.table v with
        | Link t -> map_type see t
        | Unbound _ -> t)
    | t -> t
  in
  ignore (map_type see ty);
  !found

(* Whether [ty] has no variable left. *)
let rec known c ty =
  match resolve c ty with
  | Var _ | Gen _ -> false
  | Con (_, ts) -> List.for_all (known c) ts
  | Fun (ps, r, a) -> List.for_all (known c) (a :: r :: ps)
  | Record r -> known c r
  | Row_extend (_, t, r) -> known c t && known c r
  | Row_empty | Unknown _ -> true

(* Whether what the native [e] gives comes from JavaScript, not from JSON. *)
let from_javascript (e : Ast.expr) =
  match e.kind with Var n -> String.starts_with ~prefix:"vastra.js/" n | _ -> false

(* The defaults a map given for the type [t] is filled in with. *)
let defaults_in c = function
  | Con ("macro/Defaults", [ _; Con (key, [ Con (i, _) ]) ]) ->
      defaults (int_of_string i) (Env.find key c.env.types)
  | _ -> []

(* The written type [ty] as decoding reads it: fully known, so that there
   is something to check the data against. [w]: the type as written. Data from
   [javascript] may hold its values as they are. *)
let describe ?(javascript = false) c (w : Reader.node) ty : Shape.t =
  let fail message note =
    Diagnostic.fail (Diagnostic.make ~why:"decoding" Type w.span
                       message |> Diagnostic.note note)
  in
  let unknown () =
    fail
      (Printf.sprintf "`%s` is not fully known, so JSON can't be decoded to it"
         (Reader.to_source w))
      "_ and words like number leave the type open: there is nothing to check the data \
       against"
  in
  let around = ref [] in
  let rec go ty : Shape.t =
    match resolve c ty with
    | Con (k, args) as t when itself c k -> (
        let t = zonk c (unmarked t) in
        match List.find_index (( = ) t) !around with
        | Some i -> Again i
        | None ->
            around := t :: !around;
            let s = go (opened ~marked:true c k args) in
            around := List.tl !around;
            Named s)
    | Con ("Int", []) -> Int
    | Con ("Float", []) -> Float
    | Con ("String", []) -> String
    | Con ("Bool", []) -> Bool
    | Con (("Vector" | "Buffer"), [ a ]) -> Vector (go a)
    | Con ("Option", [ a ]) -> Option (go a)
    | Record row -> Record (fields (defaults_in c ty) row)
    | t when t = json c -> Json
    | t when javascript && outside c t <> None -> Outside
    | Con (k, _) when Env.mem k c.env.types && (Env.find k c.env.types).ctors <> [] ->
        words k
    | Var _ -> unknown ()
    | t ->
        fail
          (Printf.sprintf "JSON doesn't decode to %s" (show_with (namer_of c) (zonk c t)))
          "a written type decodes JSON to strings, numbers, booleans, vectors, maps, \
           Options, Json, and types whose constructors have outside words"
  (* Data decodes to a constructor only through its outside word. *)
  and words k =
    let def = Env.find k c.env.types in
    let word (ctor, fields) =
      let says message = Printf.sprintf message (shown c.env ctor) (shown c.env k) in
      match (fields, List.assoc_opt ctor def.words) with
      | _ :: _, _ ->
          fail
            (says "`%s` holds values, so JSON can't decode to `%s`")
            "read a map, and `match` on it to make the value"
      | [], None ->
          fail
            (says "`%s` has no outside word, so JSON can't decode to `%s`")
            "a constructor's word follows it: (enum Gender Female \"female\" Male \
             \"male\")"
      | [], Some w -> (ctor, w)
    in
    Words (Util.map_in_order word def.ctors)
  and fields given row =
    match resolve c row with
    | Row_extend (k, t, rest) ->
        let t = go t in
        let filled v = Shape.Or (t, v) in
        (k, Option.fold (List.assoc_opt k given) ~none:t ~some:filled)
        :: fields given rest
    | Row_empty -> []
    | _ -> unknown ()
  in
  go ty

(* The type written on [b], if it has marks. *)
let marks_on c (b : Ast.binding) =
  Option.bind b.written (fun w -> List.assq_opt w c.written)

(* A Fn! written on what a function is given, where only a Fn can go. *)
let takes_no_action (w : Reader.node) =
  Diagnostic.fail
    (Diagnostic.make ~why:"acts" Type w.span
       "this is written with Fn!, but takes only a function that changes nothing"
    |> Diagnostic.note "it is used where nothing may change, as by par/map or in a view"
    |> Diagnostic.fix (Edit (w.span, fun text -> Some (replace_all "Fn!" "Fn" text))))

(* The type of a name of type [ty], checked against the one written on it. A native
   whose answer that fixes is told it, and a named map that holds itself keeps its
   name. *)
let written ?(site = fun w -> Written w) ?given c name (w : Reader.node option) ty span =
  Option.fold w ~none:ty ~some:(fun w ->
      let vars = Hashtbl.create 2 in
      let marked = written_type ?given ~vars c w in
      let t = unmarked marked in
      if t <> marked then c.written <- (w, marked) :: c.written;
      if outside c ty <> None && resolve c t <> resolve c ty then
        Diagnostic.fail
          (if outside c ty = Some "JSON" then
             Diagnostic.make ~why:"decoding" Type span
               "a Json value is decoded by json/decode, which gives a Result"
             |> Diagnostic.note
                  "data from outside can always be wrong: \
                   (let people::(Result [Person]) (json/decode data))"
           else
             Diagnostic.make ~why:"decoding" Type span
               "a JavaScript value is decoded where it comes back, by its call"
             |> Diagnostic.note
                  "the call's Result says the type: \
                   (let label::(Result String) @(day.format \"D MMM\"))");
      (* The natives whose answer the written type may fix: those it does are
         told. A part left open, as a Result's error, is the native's. One whose
         answer a fallback fixed is told the type where the two share it. *)
      let its = shared c ty in
      let may_fix (d, _, _) =
        (not (known c d)) || List.exists (fun v -> List.mem v its) (shared c d)
      in
      let so_far ((d, _, _) as native) = (native, deep c d) in
      let waiting = List.map so_far (List.filter may_fix c.telling) in
      unify_at c t ty span (site (name ^ Reader.to_source w));
      (* What the type written says of the part of [ty] that a native gives. *)
      let part d =
        let its = resolve c d in
        let rec find t ty =
          let ty = resolve c ty in
          if ty == its then Some t
          else
            match (resolve c t, ty) with
            | Con (_, ts), Con (_, args) ->
                List.find_map (fun (t, a) -> find t a) (List.combine ts args)
            | _ -> None
        in
        Option.value (if t == marked then None else find marked ty) ~default:d
      in
      Option.iter
        (fun either ->
          (* A function given to one whose type takes a Fn may say it takes both. *)
          if given = None || resolve c either <> plain then
            later c (fun () -> if resolve c either = plain then takes_no_action w))
        (Hashtbl.find_opt vars "Fn!");
      List.iter
        (fun (((d, otherwise, (e : Ast.expr)) as native), before) ->
          if known c d then (
            e.typed <- Told_type (describe ~javascript:(from_javascript e) c w (part d));
            c.telling <- List.filter (( != ) native) c.telling)
          else
            (* Fixed only in part, as [{:name String | _}], or to any number:
               nothing to check the data against, which describe says. What the
               lines around fixed so far is no doing of this type. *)
            let as_it_was =
              match resolve c d with
              | Var v -> can_be c v otherwise
              | _ -> deep c d = before
            in
            if not as_it_was then
              ignore (describe ~javascript:(from_javascript e) c w d))
        waiting;
      match resolve c t with Con (n, _) as t when itself c n -> t | _ -> ty)

(* A native no written type told, whose answer a let decodes, gives what it
   does otherwise, as it would once the definition is checked. *)
let untold c subject =
  List.iter
    (fun ((d, otherwise, (e : Ast.expr)) as native) ->
      match (resolve c d, resolve c subject) with
      | Var a, Var b when a = b ->
          let f = match e.kind with Var f -> f | _ -> "" in
          unify_at c otherwise d e.span (Untold f);
          c.telling <- List.filter (( != ) native) c.telling
      | _ -> ())
    c.telling

(* A let whose written type isn't Json decodes a Json value: its clauses
   meet what decoding gives, a (Result T String). *)
(* The types written on the names in a pattern. *)
let rec written_in c (p : Ast.pattern) =
  let named name =
    ignore (written c name p.written (List.assq p c.matched) p.pat_span)
  in
  match p.pat with
  | PVar n -> named (shown c.env n ^ "::")
  | PWild -> named ""
  | PCtor (_, ps) | PVector ps -> List.iter (written_in c) ps
  | PMap { parts; _ } -> List.iter (fun (_, p) -> written_in c p) parts
  | _ -> ()

(* Of two types found to be one, one that a written type can still reach. *)
let either a b = match a with Var _ -> a | _ -> b

(* A known map type can supply Options. Make ordinary constructor calls
   here so all three runs see the same map, including keys left out. *)
let option c t =
  match resolve c t with Con ("Option", [ a ]) -> Some a | _ -> None

let rec map_fields ?marked c t =
  match resolve c t with
  | Con (n, args) when itself c n -> map_fields ?marked c (opened ?marked c n args)
  | Record row ->
      let rec fields row =
        match resolve c row with
        | Row_extend (_, t, rest) when may_lack c t -> fields rest
        | Row_extend (k, t, rest) -> (k, t) :: fields rest
        | _ -> []
      in
      fields row
  | _ -> []

(* Gives back every type as it is now. *)
let checkpoint c =
  let table = Dynarray.copy c.table and holds = Hashtbl.copy c.holds in
  fun () ->
    Dynarray.iteri (Dynarray.set c.table) table;
    Hashtbl.reset c.holds;
    Hashtbl.iter (Hashtbl.replace c.holds) holds

(* Whether [f] unifies; if not, nothing changed. *)
let tentatively c f =
  let undo = checkpoint c in
  match f () with
  | () -> true
  | exception Unify _ ->
      undo ();
      false

(* Whether [a] and [b] can be one type, which they then are. *)
let agree c a b = tentatively c (fun () -> unify c a b)

(* A pattern that takes apart what a native gives tells it the type that its names have
   written, as a type on the whole would: other keys are ignored. *)
let told_by c subject patterns =
  let waits (d, _, _) =
    match resolve c d with
    | Var v -> List.mem v (variables_in (deep c subject))
    | _ -> false
  in
  let rec no_other_keys t =
    match resolve c t with
    | Con (_, ts) -> List.iter no_other_keys ts
    | Record row ->
        List.iter (fun (_, t) -> no_other_keys t) (map_fields c t);
        Option.iter (fun v -> unify c (Var v) Row_empty) (row_tail c row)
    | _ -> ()
  in
  let rec untyped (p : Ast.pattern) =
    match p.pat with
    | PCtor (_, ps) | PVector ps -> List.find_map untyped ps
    | PMap { parts; _ } -> List.find_map (fun (_, p) -> untyped p) parts
    | PInt _ -> Some p.pat_span
    | PVar _ | PWild when not (known c (List.assq p c.matched)) -> Some p.pat_span
    | _ -> None
  in
  let one open_ (p : Ast.pattern) =
    let telling = c.telling in
    match List.filter waits telling with
    | [] -> open_
    | waiting ->
        let undo = checkpoint c in
        let t = infer_pattern c (ref []) p in
        c.telling <- [];
        written_in c p;
        c.telling <- telling;
        let said (d, _, _) = match resolve c d with Var _ -> false | _ -> true in
        let told = if agree c subject t then List.filter said waiting else [] in
        List.iter (fun (d, _, _) -> no_other_keys d) told;
        if List.for_all (fun (d, _, _) -> known c d) told then (
          let tell (d, _, (e : Ast.expr)) =
            let w = Reader.node (Symbol "_") p.pat_span in
            e.typed <- Told_type (describe ~javascript:(from_javascript e) c w d)
          in
          List.iter tell told;
          c.telling <- List.filter (fun native -> not (List.memq native told)) telling;
          open_)
        else
          let missing = untyped p in
          undo ();
          if open_ = None then missing else open_
  in
  let missing span =
    Diagnostic.fail
      (Diagnostic.make ~why:"decoding" Type span
         "this has no type, so JSON can't be decoded to the map it is in"
      |> Diagnostic.note "a name has one after it: {:id id::Int | _}")
  in
  let open_ = List.fold_left one None patterns in
  if List.exists waits c.telling then Option.iter missing open_

(* The error of a Result that can have any of these types, in one order wherever they
   come from. *)
let one_of_errors c types =
  let name t = String.lowercase_ascii (show_with (namer_of c) (zonk c t)) in
  let rec join = function
    | [ t ] -> t
    | t :: rest -> Con ("macro/Errors", [ t; join rest ])
    | [] -> assert false
  in
  let by_name a b = compare (name a) (name b) in
  join (List.sort by_name types)

(* What can be a Result of type [a] or of type [b], or the tasks of them, when their
   errors differ: [a] or [b] itself, if it has the other's errors too. *)
let rec join c a b =
  let known e =
    let is = function Var v -> snd (state c v) <> None | _ -> true in
    List.for_all is (each_error (deep c e))
  in
  match (resolve c a, resolve c b) with
  | Con ("Task", [ x ]), Con ("Task", [ y ]) -> (
      match join c x y with
      | Some t -> Some (if t == x then a else if t == y then b else Con ("Task", [ t ]))
      | None -> None)
  | Con ("Result", [ x; e ]), Con ("Result", [ y; f ])
    when known e && known f && deep c e <> deep c f && agree c x y -> (
      let es = each_error (deep c e) and fs = each_error (deep c f) in
      let without es = List.filter (fun f -> not (List.exists (agree c f) es)) in
      match (without es fs, without fs es) with
      | [], _ -> Some a
      | _, [] -> Some b
      | others, _ -> Some (Con ("Result", [ x; one_of_errors c (es @ others) ])))
  | _ -> None

(* An error that a function's Result can have besides those its match tells apart: any,
   while nothing asks what it is. *)
let any_other c t =
  match resolve c t with Var v -> fst (asks (snd (state c v))) = None | _ -> false

(* Whether the Result [a], or the task of one, takes a [b] for the errors that it leaves
   open, which are then what [b] has besides those [a] names. *)
let rec takes_others c a b =
  match (resolve c a, resolve c b) with
  | Con ("Task", [ a ]), Con ("Task", [ b ]) -> takes_others c a b
  | Con ("Result", [ x; e ]), Con ("Result", [ y; f ]) -> (
      let errors = each_error (deep c f) in
      let open_ = any_other c in
      match List.rev (each_error (deep c e)) with
      | rest :: (_ :: _ as named)
        when open_ rest && (not (List.exists open_ errors)) && agree c x y ->
          let is_named e = List.exists (agree c e) named in
          let others = List.filter (fun e -> not (is_named e)) errors in
          others = [] || agree c rest (one_of_errors c others)
      | _ -> false)
  | _ -> false

(* The errors of a Result, the task of one, a vector of them or a function that gives
   one of these. *)
let rec errors_of c t =
  match resolve c t with
  | Con (("Task" | "Vector"), [ t ]) | Fun (_, t, _) -> errors_of c t
  | Con ("Result", [ _; e ]) -> each_error (deep c e)
  | _ -> []

(* The origin of the code that gives an error more types, written where it is. *)
let widened = "#widened"

(* The type of what is one value or another. *)
let meet c a b span site =
  match join c a b with
  | Some t -> t
  | None ->
      unify_at c a b span site;
      either a b

(* The [i]th of the [n] types an error can have, written with [call]. *)
let rec nth_error call n i x =
  if n = 1 then x
  else if i = 0 then call "macro/OneError" x
  else call "macro/AnotherError" (nth_error call (n - 1) (i - 1) x)

(* Whether [p] can match values of type [t], leaving both as they are. *)
let can_match c t p =
  let undo = checkpoint c in
  let its = infer_pattern c (ref []) p in
  written_in c p;
  let can = agree c its t in
  undo ();
  can

(* A clause's pattern for each type that the errors it takes can have. *)
let rec each_pattern c t (p : Ast.pattern) =
  let rec product = function
    | [] -> [ [] ]
    | ps :: rest ->
        let rest = product rest in
        List.concat_map (fun p -> List.map (List.cons p) rest) ps
  in
  let inside types ps pat =
    product (List.map2 (each_pattern c) types ps)
    |> List.map (fun ps -> { p with Ast.pat = pat ps })
  in
  match (resolve c t, p.pat) with
  (* It takes them all, or is for one already. *)
  | Con ("macro/Errors", _), PWild when p.written = None -> [ p ]
  | _, PCtor (("macro/OneError" | "macro/AnotherError"), _) -> [ p ]
  | (Con ("macro/Errors", _) as t), _ ->
      let errors = each_error (deep c t) in
      let one i error =
        let call k p = { p with Ast.pat = PCtor (k, [ p ]); written = None } in
        let plain = p.written = None && match p.pat with PVar _ -> true | _ -> false in
        if if any_other c error then plain else can_match c error p then
          List.map (nth_error call (List.length errors) i) (each_pattern c error p)
        else []
      in
      List.concat (List.mapi one errors)
  | t, PCtor (k, ps) when Env.mem k c.env.ctors ->
      let fields, whole = constructor c k p.pat_span in
      if List.length ps = List.length fields && agree c whole t then
        inside fields ps (fun ps -> PCtor (k, ps))
      else [ p ]
  | Con ("Vector", [ t ]), PVector ps ->
      inside (List.map (fun _ -> t) ps) ps (fun ps -> PVector ps)
  | _, PMap m when List.for_all (fun (k, _) -> List.mem_assoc k (map_fields c t)) m.parts
    ->
      let keys, ps = List.split m.parts in
      let field k = List.assoc k (map_fields c t) in
      let map ps = Ast.PMap { m with parts = List.combine keys ps } in
      inside (List.map field keys) ps map
  | _ -> [ p ]

(* What a match is missing, with an error it takes nowhere named by its type. *)
let rec by_type c t (missing : Exhaustive.pat) : Exhaustive.pat =
  match (resolve c t, missing) with
  | Con ("macro/Errors", [ t; others ]), C (k, [ p ]) ->
      let t = if k = "macro/OneError" then t else others in
      let first = List.hd (each_error (deep c t)) in
      if p = W then C ("why::" ^ show_with (namer_of c) first, []) else by_type c t p
  | t, C (k, ps) when Env.mem k c.env.ctors ->
      let fields, whole = constructor c k Diagnostic.nowhere in
      if agree c whole t then C (k, List.map2 (by_type c) fields ps) else missing
  | Con ("Float", _), C (n, []) when Option.is_some (int_of_string_opt n) ->
      C (n ^ ".0", [])
  | _ -> missing

let keyed c key =
  let field = fresh c in
  (Record (Row_extend (key, field, fresh c)), field)

(* The Err clauses of a with that some step can take, by where they are written. *)
let with_kept : (int, unit) Hashtbl.t = Hashtbl.create 8

(* [e] is of type [t]: written on it once every type is known, for the printers. *)
let typed_as c (e : Ast.expr) t =
  let note () =
    let t = zonk c t in
    (match e.kind with
    | Var k | Call { func = { kind = Var k; _ }; _ }
      when k = "macro/OneError" || k = "macro/AnotherError" ->
        ()
    (* A function's parameter, given each error a Result can have. *)
    | Var _ when List.length (each_error t) > 1 -> ()
    | _ when Types.misplaced t ->
        Diagnostic.fail
          (Diagnostic.make ~why:"several-errors" Type e.span
             ("this is " ^ kind (show_with (namer_of c) t) t
            ^ ", and only the error of a Result can have several types")
          |> Diagnostic.note
               "match on the Result, with a clause for each, as (Err why::String)")
    | _ -> ());
    if e.typed = Untyped then e.typed <- Type (as_written c t)
  in
  later c note;
  t

(* The same, of what is of type [t] only now. *)
let now_typed c (e : Ast.expr) t =
  later c (fun () -> e.typed <- Type (as_written c (zonk c t)))

let record_type fields =
  Record (List.fold_right (fun (k, t) r -> Row_extend (k, t, r)) fields Row_empty)

let node c span kind ty =
  let e = Ast.fresh span kind in
  ignore (typed_as c e ty);
  e

let some c (e : Ast.expr) ty =
  let result = Con ("Option", [ ty ]) in
  let func = node c e.span (Var "Some") (Fun ([ ty ], result, plain)) in
  (node c e.span (Call { func; args = [ e ] }) result, result)

let rec wrap c ty =
  match resolve c ty with
  | Con ("Option", _) -> false
  | Var v ->
      let k, asks = asks (snd (state c v)) in
      let plain a = a.value = Var v && (not a.rest) && List.for_all (wrap c) a.takes in
      number k || List.exists plain asks
  | _ -> true

(* [e], of type [ty], as it goes to an optional key: in a Some unless it is an Option,
   which [decide] settles where nothing says so yet. *)
let optional c key (e : Ast.expr) ty =
  if option c ty <> None then (e, ty)
  else if wrap c ty then some c e ty
  else
    let inner = fresh c and slot = Ast.fresh e.span e.kind in
    c.unsure <- c.unsure @ [ { passed = e; its = ty; inner; at_key = key; slot } ];
    (slot, Con ("Option", [ inner ]))

(* Whether [v] is what a key holds in a map whose other keys nothing says, as d in
   (:nick d). *)
let in_open_map c v =
  let rec has row =
    match resolve c row with
    | Row_extend (_, t, rest) -> resolve c t = Var v || has rest
    | _ -> false
  in
  let is = function
    | Link (Record row | (Row_extend _ as row)) -> row_tail c row <> None && has row
    | _ -> false
  in
  Seq.exists is (Dynarray.to_seq c.table)

(* Settles what was given to optional keys: what is an Option goes as it is, and any
   other value in a Some. One that nothing said more of by the end of the function, or
   with [all] of the form, is the value, so that a parameter passed on is given plainly.
   What a map's key holds is the Option, as the map given may then lack the key. *)
let rec decide ?(all = false) c =
  let said u = option c u.its <> None || wrap c u.its in
  let due u =
    match resolve c u.its with Var v -> all || level_of c v > c.level | _ -> true
  in
  let settle u =
    c.unsure <- List.filter (( != ) u) c.unsure;
    let as_option =
      match resolve c u.its with
      | Var v when not (said u) -> in_open_map c v
      | t -> option c t <> None
    in
    let holds = Con ("Option", [ u.inner ]) in
    let e =
      if as_option then (
        unify_at c holds u.its u.passed.span (Given_key u.at_key);
        u.passed)
      else (
        unify_at c u.inner u.its u.passed.span (Given_key u.at_key);
        fst (some c u.passed u.its))
    in
    (* Once what checks note on it is written. *)
    let fill _ =
      u.slot.kind <- e.kind;
      u.slot.typed <- e.typed;
      u.slot.origin <- e.origin;
      u.slot.acts <- e.acts
    in
    c.last <- fill :: c.last;
    decide ~all c
  in
  match (List.find_opt said c.unsure, List.find_opt due c.unsure) with
  | Some u, _ | None, Some u -> settle u
  | None, None ->
      (* What the Option holds is as open as the value is. *)
      let keep u =
        let level = match resolve c u.its with Var v -> level_of c v | _ -> c.level in
        ignore (occurs c (-1) level u.inner)
      in
      List.iter keep c.unsure

(* A key's default, of type [ty], as if it were written in a map at [span]. *)
let default_value c span ty = function
  | Whole n ->
      let e = Ast.fresh span (Ast.Int n) in
      later c (fun () -> e.typed <- Literal (num c ty));
      e
  | Decimal f -> node c span (Ast.Float f) ty
  | Text s -> node c span (Ast.Str s) ty
  | Truth b -> node c span (Ast.Bool b) ty
  | One k -> node c span (Ast.Var k) ty

let complete c span ~given:defaults expected fields =
  let given (key, (value, ty)) =
    if Option.bind (List.assoc_opt key expected) (option c) = None then (key, (value, ty))
    else (key, optional c key value ty)
  in
  let missing (key, ty) =
    let ty = unmarked ty in
    match List.assoc_opt key defaults with
    | _ when List.mem_assoc key fields -> None
    | Some v -> Some (key, (default_value c span ty v, ty))
    | None when option c ty = None -> None
    | None -> Some (key, (node c span (Var "None") ty, ty))
  in
  let fields = List.map given fields @ List.filter_map missing expected in
  let project f = List.map (fun (k, pair) -> (k, f pair)) fields in
  (project fst, record_type (project snd))

(* A plain field and an explicit Some both pass the expected type down
   to the value they hold. *)
let field_hint c (e : Ast.expr) t =
  match e.kind with
  | Call { func = { kind = Var "Some"; _ }; _ } -> t
  | _ -> Option.value (option c t) ~default:t

let rec needs_fields c expected ty =
  match resolve c ty with
  | Record row when row_tail c row = None ->
      let fields = map_fields c ty and given = defaults_in c expected in
      let needs (key, t) =
        match List.assoc_opt key fields with
        | None -> option c t <> None || List.mem_assoc key given
        | Some actual ->
            let inner = option c t in
            (inner <> None && option c actual = None)
            || needs_fields c (Option.value inner ~default:t) actual
      in
      List.exists needs (map_fields ~marked:true c expected)
  | _ -> false

(* What matches ask of a value of type [ty], or of parts of it. *)
let asked_of c ty =
  List.concat_map
    (fun v -> snd (asks (snd (state c v))))
    (variables_in (deep c ty))

(* The types a match takes where a value of type [t] is expected. *)
let asked_at c t =
  let value = deep c t in
  List.find_opt (fun a -> (not a.some) && deep c a.value = value) (asked_of c t)

(* Whether a map of type [t] has just the keys written. *)
let just c t = match deep c t with Record row -> tail row = Row_empty | _ -> true

(* Of the types a match takes where [t] is expected, the one that a map of
   type [ty] is with its optional keys supplied: one with just its keys, or the
   only one that has more, all optional, or the first that lets others be. *)
let meant c span t ty =
  match (asked_at c t, resolve c ty) with
  | Some { takes; _ }, Record row when row_tail c row = None -> (
      let rec supplied lacks take ty =
        match resolve c ty with
        | Record row when row_tail c row = None && map_fields c take <> [] ->
            let given = map_fields c ty in
            let field (k, t) =
              match (List.assoc_opt k given, option c t) with
              | None, None -> None
              | None, _ ->
                  lacks := true;
                  Some (k, t)
              | Some v, Some t when wrap c v ->
                  Some (k, Con ("Option", [ supplied lacks t v ]))
              | Some v, inner ->
                  Some (k, supplied lacks (Option.value inner ~default:t) v)
            in
            let fields = map_fields c take in
            let other (k, _) = not (List.mem_assoc k fields) in
            let others = List.filter other given in
            record_type (List.filter_map field fields @ others)
        | ty -> ty
      in
      let each take =
        let lacks = ref false in
        let ty = supplied lacks take ty in
        Option.map (fun _ -> (take, !lacks)) (can_take c ty take)
      in
      let found = List.filter_map each takes in
      let exact = List.filter (fun (take, _) -> just c take) found in
      match (List.find_opt (fun (_, lacks) -> not lacks) exact, exact, found) with
      | Some (take, _), _, _ | None, [ (take, _) ], _ | None, [], (take, _) :: _ -> take
      | None, [], [] -> t
      | None, several, _ ->
          let n = namer_of c in
          let each (t, _) = show_with n (zonk c t) in
          Diagnostic.fail
            (Diagnostic.make ~why:"matching-types" Type span
               ("this map can be " ^ String.concat " or " (List.map each several))
            |> Diagnostic.note
                 "it lacks only optional keys of each: write one of them, or give a name \
                  its type first, as (let x::Type ...)"))
  | _ -> t

let matching (span : Reader.span) message note =
  Diagnostic.fail
    (Diagnostic.make ~why:"matching-types" Type span message |> Diagnostic.note note)

(* A type named in a pattern: any value of it. *)
let is_named (p : Ast.pattern) = p.pat = PWild && p.written <> None

(* Whether a pattern reads as a type: one named, or a map of them. *)
let rec is_type (p : Ast.pattern) =
  match p.pat with
  | PMap { parts; _ } -> List.for_all (fun (_, p) -> is_type p) parts
  | _ -> is_named p

(* A clause's pattern once the types are known: a name in it that no constructor
   has is a type's, any value of it, and so is a vector of just a type, as [String]
   is anywhere. *)
let rec meaning c (p : Ast.pattern) =
  let types = c.env.types and ctors = c.env.ctors in
  match p.pat with
  | PCtor (k, _) when not (Env.mem k ctors) ->
      if not (Env.mem (type_key c.env k) types) then
        unknown c.env Name "constructor" k p.pat_span
          (List.map fst (Env.bindings ctors) @ List.map fst (Env.bindings types));
      { p with pat = PWild }
  | PCtor (k, ps) -> { p with pat = PCtor (k, List.map (meaning c) ps) }
  | PMap m ->
      let parts = List.map (fun (k, p) -> (k, meaning c p)) m.parts in
      { p with pat = PMap { m with parts } }
  | PVector ps -> (
      match List.map (meaning c) ps with
      | [ t ] when is_type t -> { p with pat = PWild }
      | ps ->
          Option.iter
            (fun (t : Ast.pattern) ->
              let t' = Reader.to_source (Option.get t.written) in
              matching t.pat_span
                (Printf.sprintf "this vector has %d items, and %s is a type"
                   (List.length ps) t')
                (Printf.sprintf
                   "give each item a name, as in item::%s: [%s] alone is a vector of any \
                    number of them"
                   t' t'))
            (List.find_opt is_named ps);
          { p with pat = PVector ps })
  | _ -> p

(* Whether a pattern is a type, or a name with one. *)
let typed (p : Ast.pattern) =
  match p.pat with PVar _ | PWild -> p.written <> None | _ -> false

(* Whether a match is on types: a clause has a map or a condition, or is a type,
   or a name with one, beside others. *)
let on_types (e : Ast.expr) clauses =
  let rec map (p : Ast.pattern) =
    match p.pat with
    | PMap _ -> true
    | PCtor (_, ps) | PVector ps -> List.exists map ps
    | _ -> false
  in
  let patterns = List.map fst clauses in
  let test = List.find_opt (fun (_, body) -> Ast.passes body) clauses in
  match (e.origin, List.find_opt map patterns, test) with
  | Some ("with" | "with step" | "later" | "on"), Some p, _ ->
      matching p.pat_span "a map's pattern goes in a match"
        "name the map here, and match on it in the body"
  | Some ("with" | "with step" | "later" | "on"), None, Some (p, _) ->
      matching p.pat_span "a condition goes in a match" "test it in the clause's lines"
  | Some ("with" | "with step" | "later" | "on"), None, None -> false
  | _, map, test ->
      map <> None || test <> None
      || (List.length clauses > 1 && List.exists typed patterns)

(* The variables of [t], each as often as it is there. *)
let variables c t = variables_in (deep c t)

(* A clause of a match on types: its pattern, the type it takes the values of, and
   which of them, as a row of the match's. One with a condition, [test], takes
   those it is true of, which no row says. *)
type clause = {
  p : Ast.pattern;
  mutable t : Types.t;
  row : Exhaustive.pat list;
  test : bool;
}

(* [e], a value of the type [t], as a pattern: what isn't written there is a _. *)
let rec as_pattern c t (e : Ast.expr) : Ast.pattern =
  let is_ctor k = Env.mem k c.env.ctors && not (Env.mem k c.env.vars) in
  let pat : Ast.pat =
    match (e.kind, resolve c t) with
    | (Int n | Hex n), Con ("Float", _) -> PFloat (Z.to_float n)
    | (Int n | Hex n), _ -> PInt n
    | Float f, _ -> PFloat f
    | Str s, _ -> PStr s
    | Bool b, _ -> PBool b
    | Vector es, Con ("Vector", [ t ]) -> PVector (List.map (as_pattern c t) es)
    | Var k, _ when is_ctor k -> PCtor (k, [])
    | Call { func = { kind = Var k; _ }; args }, t when is_ctor k ->
        let fields, whole = constructor c k e.span in
        ignore (agree c whole t);
        PCtor (k, List.map2 (as_pattern c) fields args)
    | _ -> PWild
  in
  { pat; pat_span = e.span; written = None; made = e.origin <> None; takes = None }

(* What none of [rows] matches of the values of [known], if there is something. *)
let missing ?(known = Exhaustive.W) c rows =
  Exhaustive.useful (signature c.env) rows [ known ]

let whole_row c row = missing c [ row ] = None

(* Whether a clause takes every value of its type. *)
let whole c clause = (not clause.test) && whole_row c clause.row

(* Whether [a] takes values of [b]'s type, whatever the rest of the type is. *)
let covers c a b = can_take c b a.t = Some []
let rows_for c types t =
  List.filter_map
    (fun a -> if (not a.test) && covers c a t then Some a.row else None)
    types

(* Whether a clause's type can say what is asked of [v]. That a value of any type is
   equatable or can be JSON is no test, so only the [last] clause asks for it. *)
let can_say ?(last = false) c v =
  let k, asks = asks (snd (state c v)) in
  List.for_all (fun a -> a.rest) asks
  && match k with
     | None | Some (Integer | Number | Comparable) -> true
     | Some (Encodable | Equatable) -> last
     | _ -> false

(* What a clause takes, of the type [t] its pattern, its condition or its lines need. *)
let taking ?last c (p : Ast.pattern) t =
  let several () =
    match p.written with
    | Some w ->
        matching p.pat_span
          (Printf.sprintf "`%s` doesn't say which types this clause takes"
             (Reader.to_source w))
          "write the types it takes, each in a clause of its own"
    | None ->
        matching p.pat_span "this condition is for values of several types"
          "a clause takes the type its condition needs, and this one doesn't say one: \
           test it in the lines of a clause that does"
  in
  let any = function
    | Var v as a when level_of c v < c.level -> any "same" a
    | Var v as a -> (
        if not (can_say ?last c v) then several ();
        match fst (asks (snd (state c v))) with
        | None -> a
        | k -> any (constr_name k) a)
    | t -> t
  in
  let whole = deep c t in
  let t' = map_type any whole in
  if t' = whole then t else t'

let already_matched (p : Ast.pattern) =
  matching p.pat_span "this clause can never match"
    "the clauses before it already match every value it would"

(* The type each clause of a match on types takes, but a last one for the rest.
   [need]: the type a condition needs of the value. *)
let taken_types c subject need clauses =
  let patterns = List.map fst clauses in
  let last = List.nth patterns (List.length patterns - 1) in
  let for_rest { p; test; _ } =
    p == last && (not test) && p.written = None
    && match p.pat with PVar _ | PWild -> true | _ -> false
  in
  c.level <- c.level + 1;
  let clause (p, (body : Ast.expr)) row =
    match body.kind with
    | If { condition; _ } when Ast.passes body ->
        { p; t = taking c p (need condition); row; test = true }
    | _ ->
        let t = infer_pattern c (ref []) p in
        written_in c p;
        (* Which of its errors a pattern is for says nothing of the others. *)
        (let subject = deep c subject in
         if Types.mixed subject && not (typed p) then
           let known = map_type (function Var _ -> fresh c | t -> t) subject in
           unify_at c known t p.pat_span Pattern);
        { p; t = taking c p t; row; test = false }
  in
  let types = List.map2 clause clauses (Exhaustive.rows patterns) in
  let types = List.filter (fun t -> not (for_rest t)) types in
  c.level <- c.level - 1;
  let one { p; t; _ } =
    match (resolve c t, p.written) with
    | Var _, Some w ->
        matching p.pat_span
          (Printf.sprintf "`%s` stands for any type, so this clause takes every value"
             (Reader.to_source w))
          "write _, in the last clause"
    | _ -> ()
  in
  List.iter one types;
  types

(* Each clause takes some value that those before it, [seen], leave. *)
let rec distinct c seen = function
  | [] -> ()
  | { p; t; row; _ } as clause :: rest ->
      let never rows = Exhaustive.useful (signature c.env) rows row = None in
      (if never (rows_for c seen t) then
         let first a = never (rows_for c [ a ] t) && a.p.written <> None in
         match List.find_opt first seen with
         | Some a ->
             let name = Reader.to_source (Option.get a.p.written) in
             let fix = if covers c clause a.t then "" else ": put this one before it" in
             matching p.pat_span "this clause can never match"
               ("the one for " ^ name ^ " comes first, and takes these values too" ^ fix)
         | None -> already_matched p);
      distinct c (seen @ [ clause ]) rest

(* Whether a clause takes every value of several types, as n::number does. *)
let several c clause = whole c clause && settled clause.t <> clause.t

(* The types a match takes: those its clauses match every value of. [last]: the one for
   the rest, if there is one. [known]: what is of the value, if it has a type. *)
let covering c (e : Ast.expr) ?last ?(known = fun _ -> Exhaustive.W) types =
  let missing t = missing ~known:(known t.t) c (rows_for c types t.t) in
  let full t = missing t = None in
  let all, some = List.partition (whole c) types in
  let some = List.filter (fun t -> (not t.test) && full t) some in
  let once kept t =
    let over a = a != t && covers c a t.t in
    let wider a = over a && not (covers c t a.t) in
    if List.exists over (all @ kept) || List.exists wider some then kept else t :: kept
  in
  let some = List.fold_left once [] some in
  let kept = List.filter (fun t -> List.memq t all || List.memq t some) types in
  let other t =
    match missing t with
    | Some ([ Exhaustive.C (k, _) ] as w) when k.[0] <> '{' ->
        Exhaustive.show (by_type c t.t (List.hd w))
    | _ -> (
        let named k a = if k = "same" then a else con k in
        match each_any named t.t with
        | Var _ -> "any other value"
        | any -> "any other " ^ show_with (namer_of c) (zonk c any))
  in
  (* A value written there is of one type, so taking it as one is enough. *)
  let takes t a = known a.t <> Exhaustive.W || can_take c a.t t.t <> None in
  let left t = not (List.exists (takes t) kept) in
  Option.iter
    (fun t ->
      match last with
      | None ->
          matching e.span "this match does not handle every case"
            ("missing: " ^ other t ^ " (add a clause for it, or end with a _ clause)")
      | Some (p : Ast.pattern) ->
          matching p.pat_span "this clause's lines don't take every value that reaches it"
            ("missing: " ^ other t ^ " (add a clause for it before this one)"))
    (List.find_opt left types);
  List.iter (fun t -> if not (several c t) then t.t <- settled t.t) kept;
  kept

(* What the clauses call the value matched: its name, if the program gives it one, and
   not an @ in it. *)
let matched_name c (scrutinee : Ast.expr) =
  match scrutinee.kind with
  | Var x when x.[0] <> '@' && List.mem_assoc x c.locals -> x
  | _ -> "#matched"

(* The value matched is asked for one of the types its clauses take, or, with
   one for the rest, which of them it is, if any. *)
let ask_type c subject ~rest ?(some = false) types =
  let value = fresh c in
  weigh c { value; takes = List.map (fun a -> a.t) types; rest; some };
  unify_at c subject value (List.hd types).p.pat_span Pattern

(* Whether the lines of a clause may say more of [v], a variable of its type of the
   constraint [k]: not of a _, a name or a word as number written in it. *)
let may_narrow c (p : Ast.pattern) (v, k) =
  let rec written (p : Ast.pattern) =
    match p.pat with
    | PCtor (_, ps) | PVector ps -> List.exists written ps
    | PMap { parts; _ } -> List.exists (fun (_, p) -> written p) parts
    | PVar _ | PWild ->
        p.written <> None && List.mem v (shared c (List.assq p c.matched))
    | _ -> false
  in
  (k <> None || p.written = None) && not (written p)

(* What a clause leaves open is, in it, what is known of the value. *)
let known_parts c subject { p; t; _ } =
  let own = Option.fold (fits c subject t) ~none:[] ~some:snd in
  let known (v, part) =
    match resolve c part with
    | Var _ when may_narrow c p (v, snd (state c v)) -> ()
    | part -> unify c (Var v) part
  in
  List.iter known own

(* A number in a clause, and what its condition needs, may be of fewer types in its
   lines: the clause takes the values of those. But a type from around it, or more
   keys, the whole match needs. [vars] are the clause's, and then those left. *)
let narrow c clause vars =
  let needed, written = List.partition (may_narrow c clause.p) vars in
  let now = List.map (fun (v, _) -> deep c (Var v)) needed in
  let left = List.concat_map variables_in now in
  let own v = level_of c v >= c.level && can_say c v in
  if List.exists has_keys now || not (List.for_all own left) then vars
  else (
    clause.t <- taking c clause.p (settled clause.t);
    written @ List.map (fun v -> (v, fst (asks (snd (state c v))))) left)

(* Whether each of [vars], noted with its constraint, may be any type still, but for
   that. [own]: whether one that is of a level around is. *)
let still_open c ?(own = fun _ _ -> false) vars =
  (* The rest of a map is as open once a key of it is set. *)
  let rec parts constr t =
    match resolve c t with
    | Row_extend (_, Con ("macro/Maybe", [ v ]), rest) ->
        parts constr v @ parts constr rest
    | t -> [ (t, constr) ]
  in
  let vars = List.sort_uniq compare vars in
  let left = List.concat_map (fun (v, constr) -> parts constr (Var v)) vars in
  let any = function
    | Var u, constr ->
        let k, asks = asks (snd (state c u)) in
        (level_of c u > c.level || own u asks)
        && k = constr
        && List.for_all (fun a -> a.rest) asks
    | _ -> false
  in
  let each = List.sort_uniq compare (List.map fst left) in
  List.for_all any left && List.length each = List.length left

(* A clause takes every value of its type: a _ written in it is any type still,
   once its body is checked, and a number one of any type its constraint lets it
   be. Where its lines don't say which that is, the value is of that type, in each
   clause. [result]: what the match gives. A match that goes by a type from around it
   brings its own to that one's level. *)
let as_open c subject types result ({ p; t; _ }, vars) =
  let around v =
    let has t = List.mem v (variables c t) in
    has result || List.exists (fun (_, (s : scheme)) -> has s.ty) c.locals
  in
  let still = still_open c ~own:(fun u asks -> asks <> [] && not (around u)) in
  let one_type () =
    (match unify c subject (settled t) with () -> true | exception Unify _ -> false)
    && List.for_all (fun a -> can_take c subject a.t <> None) types
  in
  let shown () =
    let only = zonk c (settled t) in
    (only, show_with (namer_of c) only)
  in
  if not (still (List.filter (fun v -> not (may_narrow c p v)) vars)) then
    matching p.pat_span
      (Printf.sprintf "this clause must take every %s, and it takes only %s"
         (Reader.to_source (Option.get p.written))
         (snd (shown ())))
      "a _ or a word in it takes every type it can be, as the clauses after take the \
       values this one doesn't: write here the type it needs"
  else if not (still vars || one_type ()) then
    let only, shown = shown () in
    matching p.pat_span
      (Printf.sprintf
         "this clause's lines take only %s, and another clause takes another type"
         (match only with Var _ -> "one type of " ^ shown | t -> kind shown t))
      "write the type here, and test the value in the lines"

(* Once the types are known, each clause of a match on types takes something.
   [known]: what is of the value, but for what a macro wrote. *)
let told_apart c subject known clauses types () =
  let subject = deep c subject in
  let never (p : Ast.pattern) =
    let n = namer_of c in
    let said t = kind (show_with n t) t in
    let ts = Option.value (one_of n (zonk c subject)) ~default:[ zonk c subject ] in
    matching p.pat_span "this clause can never match"
      ("the value matched is " ^ String.concat " or " (List.map said ts))
  in
  let full rows = missing c rows = None in
  let last = fst (List.nth clauses (List.length clauses - 1)) in
  let covered take = full (rows_for c types take) in
  let for_rest = List.length types < List.length clauses in
  let known = known subject in
  let check before (p : Ast.pattern) row =
    if not p.made then
      Exhaustive.never ~named:(by_type c subject) (signature c.env) before known row
      |> Option.iter (matching p.pat_span "this clause can never match")
  in
  let one_type () =
    let certain =
      List.fold_left
        (fun before { p; t; row; test } ->
          match can_take c subject t with
          | Some unknown when not (full before) ->
              check before p (List.hd row);
              if unknown = [] && not test then before @ [ row ] else before
          | _ -> never p)
        [] types
    in
    let all_covered a =
      (not a.rest) && a.value = subject && List.for_all covered a.takes
    in
    if for_rest then
      if full certain || List.exists all_covered (asked_of c subject) then never last
      else check certain last W
  in
  match each_error subject with
  | [ _ ] -> one_type ()
  | each ->
      let takes_none { t; _ } = List.for_all (fun a -> can_take c a t = None) each in
      List.iter (fun t -> if takes_none t then never t.p) types;
      if for_rest && List.for_all covered each then never last

(* A last clause for the rest, with a type of its own, as its lines ask only of what the
   clauses before it leave; and the variables of that, each with what is known of it. *)
let rest_clause c subject clauses =
  let p = fst (List.nth clauses (List.length clauses - 1)) in
  let copy v = (v, fresh ?constr:(fst (asks (snd (state c v)))) c) in
  let copies = List.map copy (variables c subject) in
  let own = function Var v -> List.assoc v copies | t -> t in
  let t = map_type own (deep c subject) in
  let vars = List.map (fun v -> (v, snd (state c v))) (variables c t) in
  ({ p; t; row = List.hd (Exhaustive.rows [ p ]); test = false }, vars)

(* Where the lines of such a clause only pass on its value, of the type [t], to a match:
   its variable, the types that match takes, and all that is asked of it. *)
let passed_on c t =
  match deep c t with
  | Var v as value when level_of c v > c.level -> (
      let k, asks = asks (snd (state c v)) in
      match List.filter (fun a -> not a.rest) asks with
      | [ a ] when k = None && deep c a.value = value -> Some (v, a.takes, asks)
      | _ -> None)
  | _ -> None

(* The types of a match with such a clause, once its lines are checked: those its
   clauses have, all they take, and those the value is one of. The clause has the type
   of the value if its lines ask nothing, or need a type from around the match. *)
let with_rest c e subject types ((t : clause), vars) =
  let as_value () = unify_at c subject t.t t.p.pat_span Pattern in
  let says v = level_of c v > c.level && can_say ~last:true c v in
  let passed = passed_on c t.t in
  let asked =
    match passed with
    | Some (_, takes, _) -> takes
    | None when still_open c vars || not (List.for_all says (variables c t.t)) -> []
    | None -> [ taking ~last:true c t.p t.t ]
  in
  let left t = missing c (rows_for c types t.t) <> None in
  let own = List.filter left (List.map (fun own -> { t with t = own }) asked) in
  let takes = types @ own in
  match passed with
  | _ when own = [] ->
      as_value ();
      (types, types, [])
  | None -> (types @ [ t ], takes, covering c e ~last:t.p takes)
  | Some (v, _, asks) ->
      let closed = covering c e ~last:t.p takes in
      (* Only which of them it is still matters to the other match. *)
      let asks = List.map (fun a -> { a with rest = true }) asks in
      Dynarray.set c.table v (Unbound (level_of c v, with_asks None asks));
      as_value ();
      (types, takes, closed)

let rec infer ?expected c (e : Ast.expr) =
  let ty = infer_kind c expected e in
  let meant = Option.map (fun t -> (t, meant c e.span t ty)) expected in
  let ty =
    match (e.kind, meant) with
    | Record _, Some (t, t') when t == t' -> ty
    | _, Some (_, t) when needs_fields c t ty ->
        (* Evaluate a name or call just once. Check its fields as a map
           literal, leaving the original map alone for all its other uses. *)
        let name = "#fields" in
        let read (key, _) =
          let record = Ast.fresh e.span (Var name) in
          (key, Ast.fresh e.span (Get { key; record }))
        in
        let body = Ast.fresh e.span (Record (List.map read (map_fields c ty))) in
        let result =
          with_locals c [ (name, mono ty) ] (fun () -> infer ~expected:t c body)
        in
        let original = node c e.span e.kind ty in
        let bindings = [ (Ast.name_at name e.span, original) ] in
        e.kind <- Let { bindings; body; how = Names };
        result
    | _ -> ty
  in
  typed_as c e ty

and binding_value c (b : Ast.binding) value =
  infer ?expected:(Option.map (written_type c) b.written) c value

(* The type of [value], [ty], with the marks of the type written on its name, or of
   those written on its parameters. *)
and with_marks c (b : Ast.binding) (value : Ast.expr) ty =
  match (marks_on c b, value.kind, resolve c ty) with
  | Some t, _, _ -> Some t
  | None, Var _, _ -> List.assq_opt value c.marks
  | None, Fn l, Fun (params, result, acts) ->
      let mark p t = Option.value (marks_on c p) ~default:t in
      let marked = List.map2 mark l.params params in
      if List.for_all2 ( == ) marked params then None
      else Some (Fun (marked, result, acts))
  | _ -> None

and infer_kind c expected (e : Ast.expr) =
  (* What an earlier check noted may have changed with a redefinition. *)
  e.typed <- Untyped;
  match e.kind with
  | Int n | Hex n ->
      let t = fresh ~constr:(match e.kind with Hex _ -> Integer | _ -> Number) c in
      literal c t n;
      later c (fun () -> e.typed <- Literal (num c t));
      t
  | Float _ -> float
  | Bool _ -> bool
  | Str _ -> str
  (* What is imported may start with a capital, as URL does. *)
  | Var name when Analyze.is_upper name && not (Env.mem name c.env.vars) -> (
      match constructor ~marked:true c name e.span with
      | [], result -> result
      | fields, result -> without_marks c e (Fun (fields, result, fresh c)))
  | Var name ->
      let t = either_kind c (lookup c e name) in
      if name = "vastra.window/open" then
        e.typed <- In_module (Option.value c.env.scope.module_ ~default:"");
      t
  | Keyword key ->
      let map, value = keyed c key in
      Fun ([ map ], value, fresh c)
  | Vector items ->
      let expected =
        match Option.map (resolve c) expected with
        | Some (Con ("Vector", [ t ])) -> Some t
        | _ -> None
      in
      let item i = (i, fun () -> infer ?expected c i) in
      vector (joined c ~from:(fresh c) Element (List.map item items))
  | Record fields ->
      (* Of the types a match takes here, the only one with these keys: it may not
         be this map's, so [infer] fills in what it lacks, once its type is known. *)
      let has take =
        let asks = map_fields c take in
        let extra (k, _) = not (List.mem_assoc k asks) in
        List.for_all (fun (k, t) -> List.mem_assoc k fields || option c t <> None) asks
        && not (just c take && List.exists extra fields)
      in
      let asked = Option.bind expected (asked_at c) in
      let expected =
        match asked with
        | None -> expected
        | Some a -> ( match List.filter has a.takes with [ t ] -> Some t | _ -> None)
      in
      let given = Option.fold ~none:[] ~some:(defaults_in c) expected in
      let expected = Option.fold ~none:[] ~some:(map_fields ~marked:true c) expected in
      let field (key, v) =
        let expected =
          Option.map (field_hint c v) (List.assoc_opt key expected)
        in
        (key, (v, infer ?expected c v))
      in
      let fields = Util.map_in_order field fields in
      let lacks = if asked = None then expected else [] in
      let fields, ty = complete c e.span ~given lacks fields in
      e.kind <- Record fields;
      ty
  | Get { key; record } ->
      let record_ty = infer c record in
      let map, value = keyed c key in
      unify_at c map record_ty record.span (Key_access key);
      value
  | Read { target; path } ->
      let found = read_at c (infer c target) path in
      if List.exists (function Ast.At _ -> true | Key _ -> false) path
      then
        Con ("Option", [ found ])
      else found
  | Set { target; path; value } ->
      set_at c e target path value ~adds:true
  | Update { target; path; func } ->
      change_at c (infer c target) path ~adds:false ~last:func (fun old ->
          let result = fresh c in
          let wanted = Fun ([ old ], result, plain) and found = infer c func in
          changes_nothing c wanted func found (Some "update");
          unify_at c wanted found func.span
            (Argument
               { index = List.length path + 1; func = Some "update"; origin = None });
          result)
  | Change { target = { kind = Var name; _ } as target; value } ->
      changes_names c e;
      (match Env.find_opt name c.env.vars with
      | Some s when Array.length s.vars > 0 ->
          Diagnostic.fail
            (Diagnostic.make ~why:"changing-type" Type target.span
               (Printf.sprintf "set! cannot change `%s`: its type, %s, is not fully known"
                  (shown c.env name)
                  (Types.show_scheme ~plain:true ~shown:(shown c.env) s))
            |> Diagnostic.note
                 "a name set! changes holds one type, which its let can say: \
                  (let log::[String] [])")
      | _ -> ());
      let old = lookup c target name in
      let ty =
        match value.kind with
        | Set { target; path; value = last } ->
            (* Its type is written on it too, for the printers. *)
            value.typed <- Untyped;
            typed_as c value (set_at c value target path last ~adds:false)
        | _ ->
            let marked = List.assq_opt target c.marks in
            infer ~expected:(Option.value marked ~default:old) c value
      in
      goes c old value ty value.span (Kept_type (shown c.env name, "set! and update!"));
      unit
  | Change _ -> Diagnostic.fail (Diagnostic.make ~why:"set-names" Syntax e.span
                                   "set! changes a name")
  | Send message ->
      changes_names c e;
      let ty = infer c message in
      if resolve c ty = Con (type_key c.env "vastra.window/Event", []) then
        Diagnostic.fail
          (Diagnostic.make ~why:"messages" Type message.span
             "a window's events come only from the window"
          |> Diagnostic.note "send sends the file's own messages");
      messages c ty message.span;
      unit
  | Fn lambda ->
      if e.origin <> Some "@" then c.making <- Ast.references e @ c.making;
      infer_fn ?origin:e.origin c lambda
  | Await _ ->
      Diagnostic.fail
        (Diagnostic.make ~why:"quasiquote" Syntax e.span
           "@ runs a task, and a macro's code cannot run tasks")
  | Task_of x -> (
      (match c.readers with r :: _ -> r.waits <- true | [] -> ());
      let ty = infer c x in
      let result = fresh c in
      let task = Con ("Task", [ result ]) in
      match resolve c ty with
      | Con ("Task", _) ->
          unify_at c task ty x.span Awaited;
          task
      (* A type a word constrains is not a task. *)
      | Var v when snd (state c v) = None ->
          unify_at c task ty x.span Awaited;
          task
      | other ->
          Diagnostic.fail
            (Diagnostic.make ~why:"task-run-by-at" Type x.span
               ("@ goes before a task, not a value of type "
               ^ show_with (namer_of c) (zonk c other))))
  | Run task ->
      let result = fresh c in
      unify_at c (Con ("Task", [ result ])) (infer c task) task.span Awaited;
      result
  | Copy { value; _ } -> infer c value
  | Let { bindings; body; how } -> let_ c ?expected ~how e bindings body
  (* A par/let's bindings use none of each other's names (Analyze). *)
  | Par_let { bindings; body } ->
      let_ c ?expected ~quiet:(Some together) ~how:Names e bindings body
  | If { condition; then_branch; else_branch } ->
      let quiet = if else_branch.kind = Pass then Some condition_only else c.quiet in
      let ty = quietly c quiet (fun () -> infer c condition) in
      unify_at c bool ty condition.span (Condition e.origin);
      if Ast.no_else e then (
        let given = infer c then_branch in
        let unit = infer c else_branch in
        (* One that waits is a task, and what it gives is the if's. *)
        (match (resolve c unit, resolve c given) with
        | Con ("Task", [ unit ]), Con ("Task", [ given ]) ->
            unify_at c unit given e.span (No_else e.origin)
        | _ -> unify_at c unit given e.span (No_else e.origin));
        unit)
      else
        let branch b = (b, fun () -> infer ?expected c b) in
        joined c (Branches e.origin) [ branch then_branch; branch else_branch ]
  | Platform { native; js; only } ->
      let chosen =
        match c.platform with
        | Some p -> if p = "js" then js else native
        | None ->
            Diagnostic.fail
              (Diagnostic.make ~why:"platform" Type e.span
                 "a macro runs while the program is built, on neither platform"
              |> Diagnostic.note
                   "platform goes in the code the macro gives, after its `")
      in
      (* Noted before the clauses are checked, so done after their own notes. *)
      later c (fun () ->
          e.kind <- chosen.kind;
          e.span <- chosen.span;
          e.origin <- chosen.origin;
          e.typed <- chosen.typed);
      let first, second = if only = Some "native" then (js, native) else (native, js) in
      let t = infer ?expected c first in
      unify_at c t (infer ?expected c second) second.span (Platforms only);
      t
  | Pass -> fresh c
  | Match { scrutinee; clauses } -> (
      let all = List.map (fun (p, body) -> (meaning c p, body)) clauses in
      let of_types = on_types e all in
      match (e.origin, all) with
      | Some ("with" | "with step"), ok :: errors ->
          with_step c expected e scrutinee ok errors
      | _ ->
          let subject = infer c scrutinee in
          if of_types then told_by c subject (List.map fst all);
          ask_errors c subject all;
          let clauses = each_clause c subject all in
          if of_types then by_types c expected e subject scrutinee clauses
          else
            let result = clauses_ c expected e subject scrutinee clauses in
            (* A handler's match ends with _, so that an event it doesn't take is None;
               a clause's has the one case its test leaves. *)
            if not (List.mem e.origin [ Some "on"; Some "clause" ]) then
              Exhaustive.check ~written:(as_pattern c subject scrutinee)
                ~named:(by_type c subject) (signature c.env)
                (List.map fst clauses) e.span;
            result)
  | Call { func; args } -> infer_call c expected e func args
  | Quote _ -> con "Form"
  | Quasi q ->
      let rec template = function
        | Ast.Leaf _ -> ()
        | Unquote (x : Ast.expr) -> unify_at c (con "Form") (infer c x) x.span Unquoted
        | Coll (_, items) ->
            List.iter
              (function
                | Ast.Item q -> template q
                | Splice (x : Ast.expr) ->
                    unify_at c
                      (vector (con "Form"))
                      (infer c x) x.span Unquoted)
              items
      in
      template q;
      con "Form"

(* The type of what is one of [values], each with what gives its type. *)
and joined c ?from site values =
  let join (all, typed) ((e : Ast.expr), infer) =
    let t = infer () in
    let meet all = meet c all t e.span site in
    (Some (Option.fold all ~none:t ~some:meet), (e, t) :: typed)
  in
  let all, typed = List.fold_left join (from, []) values in
  let all = Option.get all in
  List.iter (fun (e, t) -> widen c e t all) typed;
  all

(* Makes [e], a Result, the task of one, a vector of them or a function that gives one of
   these, a value of [all], whose errors have more types: ordinary code, which the runs
   need know nothing about. *)
and widen c (e : Ast.expr) ty all =
  let var n = Ast.fresh ~origin:widened e.span (Var n) in
  let call k x = Ast.fresh e.span (Call { func = var k; args = [ x ] }) in
  let pattern pat =
    { Ast.pat; pat_span = e.span; written = None; made = true; takes = None }
  in
  let taken k p = pattern (PCtor (k, [ p ])) in
  let result = "#result" in
  let input = Ast.name_at result e.span in
  let rec code ty all =
    match (resolve c ty, resolve c all) with
    | Con ("Task", [ t ]), Con ("Task", [ all ]) ->
        let each body =
          let f = Ast.fresh e.span (Fn { params = [ input ]; gives = None; body }) in
          Ast.fresh e.span (Call { func = var "task/map"; args = [ var result; f ] })
        in
        Option.map each (code t all)
    (* A local called map would be the one called here. *)
    | Con ("Vector", [ t ]), Con ("Vector", [ all ])
      when not (List.mem_assoc "map" c.locals) ->
        let each body =
          let f = Ast.fresh e.span (Fn { params = [ input ]; gives = None; body }) in
          Ast.fresh e.span (Call { func = var "map"; args = [ f; var result ] })
        in
        Option.map each (code t all)
    | Fun (params, some, _), Fun (_, all, _) ->
        let each body =
          let named i _ = "#given" ^ string_of_int i in
          let names = List.mapi named params in
          let args = List.map var names in
          let given = Ast.fresh e.span (Call { func = var result; args }) in
          let bindings = [ (input, given) ] in
          let body = Ast.fresh e.span (Let { bindings; body; how = Names }) in
          let params = List.map (fun n -> Ast.name_at n e.span) names in
          Ast.fresh e.span (Fn { params; gives = None; body })
        in
        Option.map each (code some all)
    | Con ("Result", [ _; some ]), Con ("Result", [ _; all ])
      when deep c some <> deep c all ->
        let some = each_error (deep c some) and all = each_error (deep c all) in
        let x = "#x" in
        let error i t =
          let at = Option.get (List.find_index (agree c t) all) in
          ( taken "Err" (nth_error taken (List.length some) i (pattern (PVar x))),
            call "Err" (nth_error call (List.length all) at (var x)) )
        in
        let ok = (taken "Ok" (pattern (PVar x)), call "Ok" (var x)) in
        let clauses = ok :: List.mapi error some in
        Some (Ast.fresh e.span (Match { scrutinee = var result; clauses }))
    | _ -> None
  in
  let wrap body =
    let original = node c e.span e.kind ty in
    let t = with_locals c [ (result, mono ty) ] (fun () -> infer c body) in
    unify_at c all t e.span Element;
    let bindings = [ (input, original) ] in
    e.kind <- Let { bindings; body; how = Names };
    (* Last of all, once what [e] was has its type written on it. *)
    let note () =
      original.typed <- e.typed;
      e.typed <- Type (as_written c (zonk c all))
    in
    c.later <- c.later @ [ note ]
  in
  Option.iter wrap (code ty all)

(* Checks that [e], of type [found], goes where a [wanted] does: one with fewer
   errors too, or a function that gives one. [arg]: what a call is given. Where it has
   an error that the ones before it lack, the check starts again with that call's
   function taking them all. *)
and goes ?(arg = false) c wanted (e : Ast.expr) found span site =
  let count t = List.length (errors_of c t) in
  let rec held a b =
    match (resolve c a, resolve c b) with
    | Fun (_, a, _), Fun (_, b, _) | Con ("Vector", [ a ]), Con ("Vector", [ b ]) ->
        held a b
    | a, b -> (a, b)
  in
  let all, some = held wanted found in
  let as_wanted =
    match (resolve c wanted, resolve c found) with
    | Fun (_, all, _), Fun (params, _, acts) -> Fun (params, all, acts)
    | _ -> wanted
  in
  let undo = checkpoint c in
  match if takes_others c all some then Some all else join c all some with
  | Some t when t == all && count all > 1 ->
      unify_at c wanted as_wanted span site;
      widen c e found wanted
  | Some t when arg && count t > max (count all) (count_told c e) ->
      c.level <- 0;
      Hashtbl.replace c.errors e.span.start (generalize c t);
      raise More_errors
  | _ ->
      undo ();
      unify_at c wanted found span site

and count_told c (e : Ast.expr) =
  match Hashtbl.find_opt c.errors e.span.start with
  | Some all -> List.length (errors_of c all.ty)
  | None -> 0

(* Of a Result whose error nothing says yet, clauses for errors of several types ask
   that it can have any of them, and one for the rest after them, any other. *)
and ask_errors c subject clauses =
  let error ((p : Ast.pattern), body) =
    match p.pat with PCtor ("Err", [ why ]) -> Some (p, why, body) | _ -> None
  in
  let for_rest (_, (why : Ast.pattern), _) =
    why.written = None && match why.pat with PVar _ | PWild -> true | _ -> false
  in
  let rec takes_all (p : Ast.pattern) =
    match p.pat with
    | PVar _ | PWild -> true
    | PMap m -> List.for_all (fun (_, p) -> takes_all p) m.parts
    | _ -> false
  in
  let unsaid t =
    let open_ t = match resolve c t with Var v -> snd (state c v) = None | _ -> false in
    match t with Con ("Result", [ _; e ]) -> open_ e | t -> open_ t
  in
  let asked (p, _, _) =
    let t = infer_pattern c (ref []) p in
    written_in c p;
    t
  in
  let either all t =
    match join c all t with
    | Some all -> all
    | None ->
        ignore (agree c all t);
        all
  in
  let errors = List.filter_map error clauses in
  let rest, said = List.partition for_rest errors in
  if said <> [] && unsaid (resolve c subject) then (
    let types = List.map asked said in
    let all = List.fold_left either (List.hd types) (List.tl types) in
    (* Those whose every value a clause takes leave the rest none of them. *)
    let taken t =
      let takes (_, (why : Ast.pattern), body) t' =
        takes_all why && (not (Ast.passes body)) && errors_of c t' = [ t ]
      in
      List.exists2 takes said types
    in
    let ts = errors_of c all in
    if rest <> [] && List.for_all taken ts then
      let or_ t others = Con ("macro/Errors", [ t; others ]) in
      let any = List.fold_right or_ (each_error (one_of_errors c ts)) (fresh c) in
      ignore (agree c subject (Con ("Result", [ fresh c; any ])))
    else if List.length said > 1 then ignore (agree c subject all))

(* The clauses of a match, each checked once for each type its error can have. *)
and each_clause c subject clauses =
  let one seen ((p : Ast.pattern), body) =
    let undo = checkpoint c in
    let patterns = each_pattern c subject p in
    undo ();
    (if patterns = [] then
       let kind_of t = kind (show_with (namer_of c) t) t in
       let errors = List.map kind_of (each_error (zonk c subject)) in
       matching p.pat_span "this clause can never match"
         ("the value matched is " ^ String.concat " or " errors));
    let whole (p, body) = not (typed p || Ast.passes body) in
    let before = List.map fst (List.filter whole seen) in
    let is_left p =
      let rows = Exhaustive.rows (p :: before) in
      Exhaustive.useful (signature c.env) (List.tl rows) (List.hd rows) <> None
    in
    let left = List.filter is_left patterns in
    let copy i p = (p, if i = 0 then body else Ast.rename Fun.id ~unseen:true body) in
    seen @ List.mapi copy (if left = [] then patterns else left)
  in
  if Types.mixed (deep c subject) then List.fold_left one [] clauses else clauses

(* The clauses of [e], which match [scrutinee], a [subject], checked in turn. *)
and clauses_ c expected (e : Ast.expr) subject scrutinee clauses =
  e.kind <- Match { scrutinee; clauses };
  let clause ((p : Ast.pattern), body) =
    ( body,
      fun () ->
        let binds = ref [] in
        unify_at c subject (infer_pattern c binds p) p.pat_span Pattern;
        written_in c p;
        with_locals c (List.rev !binds) (fun () -> infer ?expected c body) )
  in
  joined c (Clauses e.origin) (List.map clause clauses)

(* A step of a with: [ok], its name and what follows it, and [errors], the clauses
   the steps share, of which it has those that can take its error. One that cannot
   fail is checked as the Ok of a Result, so that they are checked too, and is then a
   let. *)
and with_step c expected (e : Ast.expr) scrutinee ok errors =
  let name =
    match fst ok with { pat = PCtor (_, [ name ]); _ } -> name | p -> p
  in
  let hint = Option.map (written_type c) name.written in
  let found = infer ?expected:hint c scrutinee in
  let fails =
    match resolve c found with
    | Con ("Result", _) | Unknown _ -> true
    | Var v -> can_be c v (Con ("Result", [ int; int ]))
    | _ -> false
  in
  let result t = if fails then found else Con ("Result", [ t; fresh c ]) in
  let subject = result found in
  ask_errors c subject (ok :: errors);
  let place ((p : Ast.pattern), _) = p.pat_span.start in
  if e.origin = Some "with" then
    List.iter (fun clause -> Hashtbl.remove with_kept (place clause)) errors;
  let takes (p, _) = List.exists (can_match c subject) (each_pattern c subject p) in
  let kept = List.filter takes errors in
  if fails then List.iter (fun p -> Hashtbl.replace with_kept (place p) ()) kept;
  let clauses = each_clause c subject (ok :: kept) in
  let check c subject = clauses_ c expected e subject scrutinee in
  let gives =
    match option c found with
    | None -> check c subject clauses
    (* An error that isn't there when the name is what the Option holds comes from
       taking an Option for a step that can stop the with. *)
    | Some held -> (
        let before = { c with later = c.later } and undo = checkpoint c in
        let copy (p, body) = (p, Ast.rename Fun.id ~unseen:true body) in
        let again = List.map copy clauses in
        try check c subject clauses
        with Diagnostic.Error d ->
          undo ();
          (match check before (result held) again with
          | exception Diagnostic.Error d' when d'.span = d.span -> Diagnostic.fail d
          | _ | (exception Diagnostic.Error _) -> ());
          let to_result text = Some ("(option/to-result " ^ text ^ " \"why\")") in
          Diagnostic.mark scrutinee.span "an Option" d
          |> Diagnostic.note "only an Err stops a with: give the None a reason"
          |> Diagnostic.fix (Edit (scrutinee.span, to_result))
          |> Diagnostic.why "with" |> Diagnostic.fail)
  in
  if fails then
    Exhaustive.check ~clauses:`With ~named:(by_type c subject) (signature c.env)
      (List.map fst clauses) scrutinee.span
  else
    later c (fun () ->
        let n = match name.pat with PVar n -> n | _ -> "_" in
        let bindings = [ (Ast.name_at n name.pat_span, scrutinee) ] in
        e.kind <- Let { bindings; body = snd ok; how = Names });
  (* Once every step is checked, each clause is some step's, if any can fail. *)
  (if e.origin = Some "with" then
     let is_kept clause = Hashtbl.mem with_kept (place clause) in
     match List.partition is_kept errors with
     | _ :: _, (p, _) :: _ ->
         Diagnostic.fail
           (Diagnostic.make ~why:"with" Type p.pat_span
              "no step of this with gives an error this clause takes")
     | _ -> ());
  gives

(* A match on types. What its clauses give is checked a level deeper, to see
   whether a clause's type is still as open as it is written. *)
and by_types c expected (e : Ast.expr) subject (scrutinee : Ast.expr) clauses =
  let level = c.level in
  let need condition =
    let value = fresh c in
    let named = [ (matched_name c scrutinee, mono value) ] in
    let t = with_locals c named (fun () ->
        quietly c (Some condition_only) (fun () -> infer c condition)) in
    unify_at c bool t condition.span (Condition (Some "match"));
    value
  in
  let types = taken_types c subject need clauses in
  let rest = List.length types < List.length clauses in
  let known ?plain t =
    if can_take c subject t = None then Exhaustive.W
    else
      let keys = Exhaustive.keys (List.map fst clauses) in
      Exhaustive.of_ast ?plain keys (as_pattern c t scrutinee)
  in
  let closed = if rest then [] else covering c e ~known types in
  if not rest then ask_type c subject ~rest closed;
  (* A clause for some values of just one of those types, as the clauses before
     leave them, is of that type. *)
  let same t =
    let rec before = function a :: rest when a != t -> a :: before rest | _ -> [] in
    let left a = missing c (rows_for c (before types) a.t) <> None in
    let taken a = Option.map (fun unknown -> (a, unknown)) (can_take c a.t t.t) in
    match List.filter_map taken (List.filter left closed) with
    | [] when (not rest) && can_take c subject t.t <> None ->
        distinct c [] types;
        already_matched t.p
    | [ (a, []) ] when not (several c a) ->
        t.t <- settled t.t;
        unify_at c a.t t.t t.p.pat_span Pattern;
        true
    | _ -> List.memq t closed && not (several c t)
  in
  let others = List.filter (fun t -> not (same t)) types in
  List.iter (known_parts c subject) others;
  let its = variables c subject in
  let own t =
    variables c t.t
    |> List.filter (fun v -> level_of c v > level && not (List.mem v its))
    |> List.map (fun v -> (v, snd (state c v)))
  in
  let left = List.map (fun t -> (t, ref (own t))) others in
  c.level <- level + 1;
  let last =
    if rest && List.exists (whole c) types then Some (rest_clause c subject clauses)
    else None
  in
  let clause (p, (body : Ast.expr)) =
    let has_type (t : clause) = t.p == p in
    let taken = List.find_opt has_type (types @ List.map fst (Option.to_list last)) in
    let q, binds, body =
      match taken with
      | Some t -> narrowed c scrutinee t body
      | None -> (p, List.map (fun n -> (n, mono subject)) (Ast.names p), body)
    in
    (* A condition is checked already, to know what its clause takes. *)
    let tested = Option.fold taken ~none:false ~some:(fun t -> t.test) in
    let lines = if tested then Ast.lines body else body in
    let type_of () =
      let t = with_locals c binds (fun () -> infer ?expected c lines) in
      List.iter (fun (t, vars) -> if t.p == p then vars := narrow c t !vars) left;
      t
    in
    ((q, body), (Ast.lines body, type_of))
  in
  let made, lines = List.split (List.map clause clauses) in
  let gives = joined c (Clauses e.origin) lines in
  let note (_, body) = if Ast.passes body then now_typed c body gives in
  List.iter note made;
  c.level <- level;
  ignore (occurs c (-1) level gives);
  let types, takes, closed =
    Option.fold last ~none:(types, types, closed) ~some:(with_rest c e subject types)
  in
  List.iter (fun (t, vars) -> as_open c subject types gives (t, !vars)) left;
  distinct c [] takes;
  let all, some = List.partition (whole c) others in
  if rest && closed <> [] then ask_type c subject ~rest:false closed
  else if all <> [] then ask_type c subject ~rest:true all;
  List.iter (fun t -> ask_type c subject ~rest:true ~some:true [ t ]) some;
  c.apart <- told_apart c subject (known ~plain:true) clauses types :: c.apart;
  (* What each clause takes is written on it, for the code that runs. *)
  let note t (q, _) =
    let told t = as_written c (deep c t) in
    q.Ast.takes <- Some (told subject, told t.t)
  in
  let noted = List.filteri (fun i _ -> i < List.length types) made in
  later c (fun () -> List.iter2 note types noted);
  e.kind <- Match { scrutinee; clauses = made };
  gives

(* In a clause, a name matched has the clause's type; any other value gets a name
   where the clause's code reads its parts. *)
and narrowed c (scrutinee : Ast.expr) { p; t; test; _ } body =
  let name =
    let own = matched_name c scrutinee in
    match p.pat with
    | PVar n -> n
    | _ -> if List.mem own (Ast.names p) then "#matched" else own
  in
  let sure p = whole_row c (List.hd (Exhaustive.rows [ p ])) in
  let body = if test then body else Clause.code sure name p body in
  let q = { p with pat = PVar name; written = None } in
  (q, [ (name, mono (settled t)) ], body)

and let_ c ?expected ?(quiet = c.quiet) ~how (e : Ast.expr) bindings body =
  let saved = c.locals in
  List.iter
    (fun ((b : Ast.binding), (value : Ast.expr)) ->
      c.level <- c.level + 1;
      let making = c.making in
      c.making <- [];
      (match value.kind with Fn _ -> c.naming <- Some b.name | _ -> ());
      let ty =
        quietly c quiet (fun () ->
            match how with
            | Changes ->
                let ty = changed c e b value in
                Analyze.unread b.name e.span body;
                ty
            (* Within its body its name is monomorphic, as a top-level one's is. *)
            | Recursive -> calls_itself c b (mono (fresh c)) value
            | Names -> binding_value c b value)
      in
      (match c.calls with
      | call :: _ when b.name = Analyze.ran && call.made == value -> call.line <- Some ty
      | _ -> if b.name = Analyze.ran then dropped c value.span ty "this line");
      ignore (written c (shown c.env b.name ^ "::") b.written ty value.span);
      let made = c.making in
      c.making <- made @ making;
      c.level <- c.level - 1;
      decide c;
      (match value.kind with Fn _ -> generic c value ty | _ -> monomorphic c ty);
      (* What a native waits to be told is one type too. *)
      List.iter (fun (d, _, _) -> ignore (occurs c (-1) c.level d)) c.telling;
      c.bound <- (b, ty) :: c.bound;
      let scheme = generalize ?marked:(with_marks c b value ty) c ty in
      c.made <- (scheme, made) :: c.made;
      c.locals <- (b.name, scheme) :: c.locals)
    bindings;
  let ty = infer ?expected c body in
  c.locals <- saved;
  ty

(* The type [make] finds for code where nothing may change, if [quiet] says so. *)
and quietly c quiet make =
  let around = c.quiet in
  c.quiet <- quiet;
  let ty = make () in
  c.quiet <- around;
  ty

(* The type of a function that may call itself, [self] being its type there. *)
and calls_itself c (name : Ast.binding) self value =
  let meets s = agree c self.ty (instantiate c s) in
  let known = Hashtbl.find_opt c.errors name.name_span.start in
  let told = Option.fold known ~none:true ~some:meets in
  let ty = with_locals c [ (name.name, self) ] (fun () -> infer c value) in
  (match (resolve c self.ty, resolve c ty) with
  | Fun (params, inside, _), Fun (_, gives, _) when told -> (
      match join c inside gives with
      (* They grow without end where each call puts its error in another. *)
      | Some all when all != inside && List.length (errors_of c all) < 20 ->
          let any = Fun (List.map (fun _ -> fresh c) params, all, fresh c) in
          c.level <- 0;
          let any = generalize c any in
          if c.trying && List.mem name.name c.env.waiting then
            raise (More_ahead (name.name, any));
          Hashtbl.replace c.errors name.name_span.start any;
          raise More_errors
      | _ -> ())
  | _ -> ());
  unify_at c self.ty ty name.name_span (Recursion name.name);
  ty

(* A set! or update! line of a function's own name keeps its type, so it adds no key;
   and no function made since holds the name, which would keep the old one. *)
and changed c (line : Ast.expr) (b : Ast.binding) (value : Ast.expr) =
  let name = shown c.env b.name in
  let old = List.assoc b.name c.locals in
  if List.exists (fun (_, o) -> o == old) c.around then
    Diagnostic.fail
      (Diagnostic.make ~why:"set-names" Type b.name_span
         (Printf.sprintf "set! cannot change `%s`: it is named outside this function"
            name)
      |> Diagnostic.note
           "a function changes its own names, its parameters and lets, and the file's");
  let rec since = function
    | (n, s) :: rest when s != old -> (n, s) :: since rest
    | _ -> []
  in
  List.iter
    (fun (n, s) ->
      match List.assq_opt s c.made with
      | Some uses when List.mem b.name uses && holds_function c s.ty ->
          Diagnostic.fail
            (Diagnostic.make ~why:"set-names" Type line.span
               (Printf.sprintf "`%s` holds `%s`, and would keep the old one" n name)
            |> Diagnostic.note
                 (Printf.sprintf "give `%s` to `%s` as a parameter instead" name n))
      | _ -> ())
    (since c.locals);
  let ty =
    match value.kind with
    | Set { target; path; value = last } ->
        typed_as c value (set_at c value target path last ~adds:false)
    | _ -> infer ~expected:(Option.value old.marked ~default:old.ty) c value
  in
  let kept = instantiate c old in
  goes c kept value ty value.span (Kept_type (name, "set! and update!"));
  kept

(* Whether a value of type [ty] may hold a function: a task holds what it runs. *)
and holds_function c ty =
  match resolve c ty with
  | Fun _ | Con ("Task", _) -> true
  | Con (_, ts) -> List.exists (holds_function c) ts
  | Record r -> holds_function c r
  | Row_extend (_, t, r) -> holds_function c t || holds_function c r
  | _ -> false

and set_at c (e : Ast.expr) target path last ~adds =
  change_at c (infer c target) path ~adds ~last (fun old ->
      let expected = field_hint c last old in
      let ty = infer ~expected c last in
      match List.rev path with
      | Ast.Key (key, _) :: _ when option c old <> None ->
          let value, ty = optional c key last ty in
          e.kind <- Set { target; path; value };
          ty
      | _ -> ty)

(* The type of [ty] once what is at [path] becomes [change old]. With
   [adds] (set), the last step may be a key the map lacks, which is added. *)
and change_at c ty path ~adds ~(last : Ast.expr) change =
  match path with
  | [] -> change ty
  | Ast.Key (key, span) :: rest ->
      no_key_into_vector c ty key span;
      (* A named map that holds itself changes as its map. *)
      let ty =
        match resolve c ty with Con (n, args) when itself c n -> opened c n args | t -> t
      in
      let old = field_at c ty key span ~unsure:(adds && rest = []) in
      let row = match resolve c ty with Record row -> row | other -> other in
      Record (replace_field c row key (change_at c old rest ~adds ~last change))
  | Ast.At index :: rest ->
      let elem = element_at c ty index in
      unify_at c elem (change_at c elem rest ~adds ~last change) last.span Kept_element;
      ty

(* The type of what [path] reaches in [ty], for get. *)
and read_at c ty path =
  match path with
  | [] -> ty
  | Ast.Key (key, span) :: rest ->
      no_key_into_vector c ty key span;
      read_at c (field_at c ty key span) rest
  | Ast.At index :: rest -> read_at c (element_at c ty index) rest

(* Steps of a path, shared by get, set and update. A keyword cannot step
   into a vector. *)
and no_key_into_vector c ty key span =
  match resolve c ty with
  | Con (("Vector" | "Buffer"), _) ->
      Diagnostic.fail
        (Diagnostic.make ~why:"paths" Type span
           (Printf.sprintf "a step into a vector is an index (an Int), not a key like :%s"
              key))
  | _ -> ()

(* The type of [key] in the map [ty], which must have it. *)
and field_at ?(unsure = false) c ty key span =
  let field = if unsure then maybe (fresh c) else fresh c in
  unify_at c (Record (Row_extend (key, field, fresh c))) ty span (Changed_key key);
  field

(* The type of an element of the vector [ty], with [index] checked as its index. *)
and element_at c ty (index : Ast.expr) =
  (match resolve c ty with
  | Record _ ->
      Diagnostic.fail
        (Diagnostic.make ~why:"paths" Syntax index.span
           "a map's key in a path is written as a keyword, like :name")
  | _ -> ());
  let elem = fresh c in
  unify_at c (vector elem) ty index.span Path_step;
  unify_at c int (infer c index) index.span Path_index;
  elem

(* [row] with [key]'s type replaced, keeping the keys' order. *)
and replace_field c row key ty =
  match resolve c row with
  | Row_extend (k, _, rest) when k = key -> Row_extend (k, ty, rest)
  | Row_extend (k, f, rest) -> Row_extend (k, f, replace_field c rest key ty)
  | other -> Row_extend (key, ty, other)

(* [expected]: the parameter and result types where the function is passed, so
   a mistake in its body is reported in the body. *)
and infer_fn ?expected ?origin c (l : Ast.lambda) =
  let params =
    match expected with
    | Some (types, _, _) ->
        List.map2 (fun (p : Ast.binding) t -> (p.name, t)) l.params types
    | None -> Util.map_in_order (fun (p : Ast.binding) -> (p.name, fresh c)) l.params
  in
  List.iter2
    (fun (p : Ast.binding) (_, t) ->
      ignore (written ~given:true c (shown c.env p.name ^ "::") p.written t p.name_span);
      c.bound <- (p, t) :: c.bound)
    l.params params;
  let origin' = c.origin and around = c.around in
  let place = c.place and quiet = c.quiet and readers = c.readers in
  let acted = c.acts and calls = c.calls and params_around = c.params in
  c.acts <- fresh c;
  c.calls <- [];
  c.quiet <- None;
  let schemes =
    List.map2
      (fun (p : Ast.binding) (n, t) -> (n, mono ?marked:(marks_on c p) t))
      l.params params
  in
  (match origin with
  (* A function @ makes runs when the task does, as part of the one written. *)
  | Some "@" -> ()
  (* A handler's body and a view are top-level code. *)
  | Some (("on" | "view") as form) ->
      c.around <- c.locals;
      c.place <- (if form = "on" then Top else View_body);
      c.readers <- []
  | _ ->
      let named = c.naming in
      c.naming <- None;
      c.around <- c.locals;
      c.place <- In_fn named;
      c.params <- schemes @ c.params;
      let this = { named; does = c.acts; waits = false } in
      if named <> None then c.readers <- [ this ]
      else if readers <> [] then c.readers <- this :: readers);
  c.origin <- origin;
  let wanted =
    match (l.gives, expected) with
    | Some w, _ -> Some (written_type c w)
    | None, Some (_, result, _) when origin = Some "@" -> Some result
    | _ -> None
  in
  let body = with_locals c schemes (fun () -> infer ?expected:wanted c l.body) in
  let at = (Ast.value_of l.body).span in
  let body =
    let site w = Gives w and name (p : Ast.binding) = p.name in
    let taken = "[" ^ String.concat " " (List.map name l.params) ^ "]::" in
    written ~site c taken l.gives body at
  in
  settle c;
  let fn_acts = c.acts in
  c.acts <- acted;
  c.calls <- calls;
  c.params <- params_around;
  c.place <- place;
  c.quiet <- quiet;
  c.readers <- readers;
  c.around <- around;
  c.origin <- origin';
  let gives (_, result, reason) =
    goes ~arg:true c result l.body body at reason;
    result
  in
  let body = Option.fold expected ~none:body ~some:gives in
  Fun (List.map snd params, body, fn_acts)

and infer_call c expected (e : Ast.expr) (func : Ast.expr) args =
  let func_ty = infer c func in
  let name = match func.kind with Var n -> Some n | _ -> None in
  (* What its arguments are for: what the type expected of a constructor holds, or its
     parameters' types, as they are written where [func] says them. *)
  let wanted =
    match (Option.map (resolve c) expected, List.assq_opt func c.marks) with
    | Some (Con (t, args)), _ when Option.bind name (constructs c) = Some t ->
        let fields = fields_of ~marked:true (Env.find t c.env.types) (Option.get name) in
        List.map (substitute (Array.of_list args)) fields
    | _, Some (Fun (params, _, _)) -> params
    | _ -> ( match resolve c func_ty with Fun (params, _, _) -> params | _ -> [])
  in
  (* What @ makes gives the task its function is written to, whose errors may be
     more than this one has. *)
  let rec without_error t =
    match resolve c t with
    | Con ("Task", [ t ]) -> Con ("Task", [ without_error t ])
    | Con ("Result", [ t; _ ]) -> Con ("Result", [ t; fresh c ])
    | Var v when snd (state c v) = None -> fresh c
    | t -> t
  in
  (match (func.origin, expected, resolve c func_ty) with
  | Some "@", Some t, Fun (_, ret, _) -> (
      try unify c ret (unmarked (without_error t)) with Unify _ -> ())
  | _ -> ());
  let args = with_last c e func wanted args in
  let ret = call_type c func func_ty name args e.span ~wanted in
  (match resolve c func_ty with
  | Fun (_, _, action) ->
      c.calls <- { made = e; action; quiet = c.quiet; line = None } :: c.calls
  | _ -> ());
  ret

(* [args], with a last map left out that may be: one whose keys can all be missing. *)
and with_last c (e : Ast.expr) func wanted args =
  let can_be_left_out last =
    let given = defaults_in c last and keys = map_fields ~marked:true c last in
    let optional (k, t) = option c t <> None || List.mem_assoc k given in
    keys <> [] && List.for_all optional keys
  in
  match List.drop (List.length args) wanted with
  | [ last ] when can_be_left_out last ->
      let args = args @ [ Ast.fresh e.span (Ast.Record []) ] in
      e.kind <- Call { func; args };
      args
  | _ -> args

(* What a dot reaches into is JavaScript's. *)
and reached c func (owner : Ast.expr) path ty =
  try unify c (Con (type_key c.env "vastra.js/Value", [])) ty
  with Unify _ ->
    let ty = zonk c ty in
    let name = match owner.kind with Var n -> shown c.env n | _ -> "" in
    let d =
      Diagnostic.make ~why:"javascript" Type owner.span
        (Printf.sprintf "`%s` is %s, and a dot reaches into JavaScript" name
           (kind (show_with (namer_of c) ty) ty))
    in
    Diagnostic.fail
      (match ty with
      | Record _ -> by_keys func name path d
      | _ ->
          Diagnostic.note
            "it goes after a js/Value, as a name in :import or what a call gives" d)

and call_type c (func : Ast.expr) func_ty name args span ~wanted =
  let origin = func.origin in
  (* The errors a call's arguments were found to have, before the check started again. *)
  let told (param, (arg : Ast.expr)) =
    let e = match arg.kind with Fn l -> l.body | _ -> arg in
    let rec gives t =
      match resolve c t with
      | Fun (_, t, _) | Con ("Vector", [ t ]) -> gives t
      | t -> t
    in
    if origin = Some widened then None
    else
      Hashtbl.find_opt c.errors e.span.start
      |> Option.map (fun all -> (count_told c e, gives param, instantiate c all))
  in
  let check params type_of =
    if List.length params <> List.length args then
      Diagnostic.fail
        (Diagnostic.make ~why:"arity" Type span
           (Printf.sprintf "%s expects %s, but was given %d"
              (match name with
              | Some n -> "`" ^ shown c.env n ^ "`"
              | None -> "this function")
              (Diagnostic.plural (List.length params) "argument")
              (List.length args)));
    List.filter_map told (List.combine params args)
    |> List.sort (fun (a, _, _) (b, _, _) -> compare b a)
    |> List.iter (fun (_, gives, all) -> ignore (agree c gives all));
    List.iteri
      (fun index (param, (arg : Ast.expr)) ->
        let found = type_of index param arg in
        let at = (Ast.value_of arg).span in
        changes_nothing c param arg found name;
        if index = 0 && origin = Some "." then reached c func arg (List.nth args 1) found
        else
          let site = Argument { index; func = name; origin } in
          if origin = Some widened then unify_at c param found at site
          else goes ~arg:true c param arg found at site)
      (List.combine params args)
  in
  match resolve c func_ty with
  | Fun (params, ret, _) ->
      (* In order: a function given where a function is expected is checked
         knowing its parameters' types, as far as the earlier arguments tell. *)
      check params (fun index param (arg : Ast.expr) ->
          match (arg.kind, resolve c param) with
          | Fn l, Fun (types, result, _) when List.length types = List.length l.params ->
              let origin = if arg.origin <> None then arg.origin else origin in
              (* Its lines say which errors a parameter takes, of those it is given. *)
              let several t = List.length (each_error (resolve c t)) > 1 in
              let types = List.map (fun t -> if several t then fresh c else t) types in
              infer_fn
                ~expected:(types, result, Returned { index; func = name; origin })
                ?origin:arg.origin c l
          | _ -> infer ~expected:(List.nth wanted index) c arg);
      ret
  (* A type a word constrains is not a function. *)
  | Var v when snd (state c v) = None -> (
      let arg_tys = Util.map_in_order (infer c) args in
      (* The arguments may have told what the function is. *)
      match resolve c func_ty with
      | Fun (params, ret, _) ->
          check params (fun index _ _ -> List.nth arg_tys index);
          ret
      | _ ->
          let ret = fresh c in
          unify_at c (Fun (arg_tys, ret, fresh c)) func_ty func.span (Callee name);
          ret)
  (* A task is run with @, not called: (clock/now) is @clock/now. *)
  | Con ("Task", _) ->
      let what =
        Option.fold name ~none:"this" ~some:(fun n -> "`" ^ shown c.env n ^ "`")
      in
      let unwrap text =
        let n = String.length text in
        if args = [] && n > 2 && text.[0] = '(' && text.[n - 1] = ')' then
          Some ("@" ^ String.sub text 1 (n - 2))
        else None
      in
      Diagnostic.fail
        (Diagnostic.make Type func.span (what ^ " is a task, not a function")
        |> Diagnostic.note "a task gives its value where @ runs it"
        |> Diagnostic.fix (Edit (span, unwrap))
        |> Diagnostic.why "task-run-by-at")
  | other ->
      let shown = show_with (namer_of c) (zonk c other) in
      Diagnostic.fail
        (Diagnostic.make ~why:"one-type" Type func.span
           ("this is not a function; it has type " ^ shown))

(* A native's type: every lowercase name is a variable; the words of [constraints],
   number and the others (optionally followed by digits), are constrained ones, and so
   is child, a child of the html (Html msg). *)
let native_scheme ?later env (node : Reader.node) =
  let vars = ref [] in
  let rec var name span =
    match List.assoc_opt name !vars with
    | Some (g, _) -> Gen g
    | None ->
        let digits = ref (String.length name) in
        while !digits > 0 && name.[!digits - 1] >= '0' && name.[!digits - 1] <= '9' do
          decr digits
        done;
        let base = String.sub name 0 !digits in
        let constr =
          if base = "child" then
            Some (Child (Con (type_key env "vastra.html/Html", [ var "msg" span ])))
          else
            List.assoc_opt base constraints
        in
        let g = List.length !vars in
        vars := (name, (g, constr)) :: !vars;
        Gen g
  in
  (* (Told T): what the type written on a let tells the native, else T. *)
  let told = ref None in
  let rec untold (n : Reader.node) =
    match n.form with
    | List [ { form = Symbol "Told"; _ }; t ] ->
        told := Some t;
        { n with form = Symbol "told" }
    | List items -> { n with form = List (List.map untold items) }
    | _ -> n
  in
  let ty = parse_type ?later env var (untold node) in
  let told =
    Option.map
      (fun t ->
        let g = match var "told" node.span with Gen g -> g | _ -> assert false in
        (g, parse_type env var t))
      !told
  in
  let a = Array.make (List.length !vars) None in
  List.iter (fun (_, (g, k)) -> a.(g) <- k) !vars;
  let marked = if unmarked ty = ty then None else Some ty in
  { vars = a; ty = unmarked ty; holds = []; told; marked }

type definition = Ast.binding * Ast.binding list * Ast.ctor list * Reader.node option

(* Refuses a type that never comes back to one already seen, as with (Nest [a]) in
   (Nest a): the list of the types in it has no end, and decoding or printing one
   needs them all. A parameter of such a type comes back to itself with more around
   it. *)
let ends env (group : (string * definition) list) =
  (* What parameter [i] of [key] is given to there: a parameter of a type in it,
     whether with more around it, and all that type is given. *)
  let steps (key, i) =
    let found = ref [] in
    let mentions t = map_type (fun x -> if x = Gen i then Row_empty else x) t <> t in
    let con k args =
      let step j t = if mentions t then found := ((k, j), t <> Gen i, args) :: !found in
      List.iteri step args;
      Con (k, args)
    in
    let d = Env.find key env.types in
    Option.to_list (Option.map (current env) d.shape) @ List.concat_map snd d.ctors
    |> List.iter (fun t -> ignore (map_type ~con Fun.id t));
    List.rev !found
  in
  let rec reached seen at =
    let go seen (next, _, _) = reached seen next in
    if List.mem at seen then seen else List.fold_left go (at :: seen) (steps at)
  in
  let endless at =
    let back (next, more, _) = more && List.mem at (reached [] next) in
    Option.map (fun step -> (at, step)) (List.find_opt back (steps at))
  in
  let params (key, (_, params, _, _)) = List.mapi (fun i _ -> (key, i)) params in
  let all = List.fold_left reached [] (List.concat_map params group) in
  match List.find_map endless (List.rev all) with
  | None -> ()
  | Some ((key, i), ((k, j), _, args)) ->
      (* It may be an older type, holding one that is defined again here. *)
      let (name : Ast.binding), params, _, _ =
        Option.value (List.assoc_opt key group) ~default:(snd (List.hd group))
      in
      let n = namer ~shown:(shown env) () in
      let call i (p : Ast.binding) = Hashtbl.replace n.names (Gen i) p.name in
      List.iteri call params;
      let given t =
        show_with n (Con (k, List.mapi (fun m a -> if m = j then t else a) args))
      in
      let its = shown env key in
      Diagnostic.fail
        (Diagnostic.make ~why:"infinite-type" Type name.name_span
           (Printf.sprintf "`%s` holds a bigger `%s` each time, without end" its its)
        |> Diagnostic.note
             (Printf.sprintf "inside %s, write %s, or a type without `%s`, as %s"
                (if k = key then "itself" else "it")
                (given (Gen i))
                (show_with n (Gen i))
                (given str)))

let taken span called by =
  Diagnostic.fail
    (Diagnostic.make ~why:"types" Type span
       (Printf.sprintf "`%s` is the name of %s already" called by)
    |> Diagnostic.note
         "give this one a name of its own: a match could not tell the two apart")

(* Types defined together, each kept under its key: each may name the others
   and itself, and a named map that does is kept as its name. A
   type is equatable unless a field holds a function; parameters count as
   equatable. *)

let new_types env (group : (string * definition) list) =
  let keys = List.map fst group in
  let stubs =
    List.fold_left
      (fun types (key, (_, params, _, shape)) ->
        let stub =
          {
            (primitive (List.length params)) with
            holds_itself = shape <> None;
            defaults = Option.fold shape ~none:[] ~some:(given_in env);
          }
        in
        Env.add key stub types)
      env.types group
  in
  let env' = { env with types = stubs } in
  let one env (key, ((name : Ast.binding), params, (ctors : Ast.ctor list), shape)) =
    let index = List.mapi (fun i (p : Ast.binding) -> (p.name, i)) params in
    let var v span =
      match List.assoc_opt v index with
      | Some i -> Gen i
      | None when v = "Fn!" -> acts
      | None ->
          Diagnostic.fail
            (Diagnostic.make ~why:"unknown-name" Name span
               (Printf.sprintf "unknown type variable `%s`" v)
            |> Diagnostic.note
                 (Printf.sprintf "declare it as a parameter: (%s (%s ... %s) ...)"
                    (if shape = None then "enum" else "type")
                    (shown env name.name) v))
    in
    let maps = { key; count = 0; given = [] } in
    let parse = parse_type ~given:true ~maps env' var in
    let fields =
      Util.map_in_order
        (fun (c : Ast.ctor) ->
          if Env.mem c.ctor_name env.ctors then
            Diagnostic.fail
              (Diagnostic.make ~why:"defined-once" Type c.ctor_span
                 (Printf.sprintf "the constructor `%s` is already defined"
                    (shown env c.ctor_name)));
          let called = shown env c.ctor_name in
          let types = List.map (type_key env) (spelled env called) in
          let is t (field : Reader.node) =
            match field.form with
            | Symbol n | List ({ form = Symbol n; _ } :: _) -> type_key env n = t
            | _ -> false
          in
          Option.iter
            (fun t ->
              if t <> key && not (List.exists (is t) c.fields) then
                taken c.ctor_span called "a type")
            (List.find_opt (fun t -> Env.mem t env'.types) types);
          (c.ctor_name, Util.map_in_order parse c.fields))
        ctors
    in
    let shape = Option.map parse shape in
    let all = List.map (fun t -> ("", [ t ])) (Option.to_list shape) @ fields in
    let marked = List.filter (fun (_, ts) -> List.map unmarked ts <> ts) all in
    let parsed = List.map (fun (k, ts) -> (k, List.map unmarked ts)) fields in
    let shape = Option.map unmarked shape in
    let rec names = function
      | Con (n, args) -> List.mem n keys || List.exists names args
      | Fun (ps, r, _) -> List.exists names (r :: ps)
      | Record r -> names r
      | Row_extend (_, f, rest) -> names f || names rest
      | _ -> false
    in
    let rec equatable = function
      | Gen _ -> true
      | Con (n, args) ->
          (List.mem n keys || (Env.find n env'.types).equatable)
          && List.for_all equatable args
      | Record r -> equatable r
      | Row_extend (_, f, rest) -> equatable f && equatable rest
      | Fun _ -> false
      | _ -> true
    in
    (* A type without constructors is opaque (its values come from natives):
       not equatable. *)
    let def =
      {
        (primitive (List.length params)) with
        shape;
        ctors = parsed;
        words =
          List.filter_map
            (fun (c : Ast.ctor) -> Option.map (fun w -> (c.ctor_name, w)) c.word)
            ctors;
        equatable =
          (match shape with
          | Some t -> equatable t
          | None ->
              parsed <> [] && List.for_all (fun (_, fs) -> List.for_all equatable fs) parsed);
        holds_itself = Option.fold shape ~none:false ~some:names;
        defaults = maps.given;
        marked;
      }
    in
    {
      env with
      types = Env.add key def env.types;
      ctors = List.fold_left (fun m (k, _) -> Env.add k key m) env.ctors parsed;
    }
  in
  let env = List.fold_left one env group in
  ends env group;
  env

(* [env] without the current version of [name]'s constructors. *)
let without_ctors env name =
  let key = type_key env name in
  { env with ctors = Env.filter (fun _ t -> t <> key) env.ctors }

let keyed env (defs : definition list) =
  List.map (fun (((name : Ast.binding), _, _, _) as d) -> (type_key env name.name, d))
    defs

(* Whether the types are defined already, as something else than these
   definitions. The same definitions again (a file submitted twice) change
   nothing. *)
let changes env (defs : definition list) =
  let old ((name : Ast.binding), _, _, _) =
    let key = type_key env name.name in
    Option.map (fun o -> (key, o)) (Env.find_opt key env.types)
  in
  match List.filter_map old defs with
  | [] -> false
  | olds ->
      let without env ((name : Ast.binding), _, _, _) =
        let key = type_key env name.name in
        { (without_ctors env name.name) with types = Env.remove key env.types }
      in
      let env = List.fold_left without env defs in
      let env = new_types env (keyed env defs) in
      List.exists (fun (key, o) -> Env.find_opt key env.types <> Some o) olds

(* Definitions that change types are new versions of them. *)
let define_types env (defs : definition list) =
  let exists ((name : Ast.binding), _, _, _) = Env.mem name.name env.types in
  if List.exists exists defs && not (changes env defs) then env
  else
    let version env (((name : Ast.binding), _, _, _) as d) =
      if not (exists d) then (
        (* Only a new one: a value may have the name of a type it carries. *)
        let called = shown env name.name in
        let value = List.find_map (fun n -> Env.find_opt n env.ctors) in
        Option.iter
          (fun t ->
            taken name.name_span called (Printf.sprintf "a value of `%s`" (shown env t)))
          (value (spelled env called));
        env)
      else
        let v = 1 + Option.value (Env.find_opt name.name env.type_versions) ~default:0 in
        let env = without_ctors env name.name in
        { env with type_versions = Env.add name.name v env.type_versions }
    in
    let env = List.fold_left version env defs in
    new_types env (keyed env defs)

(* A new unknown of [owner]'s. *)
let unknown c owner constr =
  let u = Ints.cardinal c.unknowns in
  c.unknowns <- Ints.add u (Open constr) c.unknowns;
  Unknown (u, owner)

(* A function used above its definition, by a function it uses too:
   until it is defined its type is an unknown, which its uses fix and its
   definition must fit. [known]: what is known of it already. *)
let ahead ?(known = { (mono (Gen 0)) with vars = [| None |] }) (env : env) name =
  let first = Ints.cardinal env.unknowns in
  let parts = Array.mapi (fun i _ -> Unknown (first + i, name)) known.vars in
  let add i k unknowns =
    Ints.add (first + i) (Open (Option.map (map_constr (substitute parts)) k)) unknowns
  in
  let all = Array.to_list (Array.mapi add known.vars) in
  {
    env with
    unknowns = List.fold_left (fun unknowns add -> add unknowns) env.unknowns all;
    vars = Env.add name (mono (substitute parts known.ty)) env.vars;
    waiting = name :: env.waiting;
  }


(* [ty] as the session keeps it: the names' unknowns as such, and each
   variable left, a new unknown of [owner]'s. *)
let kept c owner ty =
  map_type
    (function
      | Var v ->
          let u = unknown c owner (snd (state c v)) in
          Dynarray.set c.table v (Link u);
          u
      | t -> t)
    (zonk ~lazily:true c ty)

(* What an empty vector or None leaves open in a name's
   starting value waits for its uses: a variable whose every place is in one
   of them, outside any function. *)
let wait c owner ty =
  let places = ref [] in
  let rec go fn ok ty =
    match resolve c ty with
    | Var v when level_of c v > c.level -> places := (v, ok && not fn) :: !places
    | Con (("Vector" | "Buffer" | "Option"), args) -> List.iter (go fn true) args
    | Con (_, args) -> List.iter (go fn false) args
    | Fun (ps, r, _) -> List.iter (go true false) (r :: ps)
    | Record r -> go fn false r
    | Row_extend (_, t, r) ->
        go fn false t;
        go fn false r
    | _ -> ()
  in
  go false false ty;
  List.iter
    (fun (v, _) ->
      let waits = List.for_all (fun (w, ok) -> w <> v || ok) !places in
      if resolve c (Var v) = Var v && waits then
        Dynarray.set c.table v (Link (unknown c owner (snd (state c v)))))
    (List.rev !places)

(* A name defined again keeps its old type, with what its uses fixed, as far
   as [ty], its starting value's, fits it: under each key the two share, so
   that a key whose type did not change keeps its value. *)
let rec share c ty old =
  let rec fields row =
    match resolve c row with Row_extend (k, t, rest) -> (k, t) :: fields rest | _ -> []
  in
  if tentatively c (fun () -> unify c ty old) then old
  else
    match (resolve c ty, resolve c old) with
    | Record r, Record o ->
        let rec row r =
          match resolve c r with
          | Row_extend (k, t, rest) ->
              let old = List.assoc_opt k (fields o) in
              let t = Option.fold old ~none:t ~some:(share c t) in
              Row_extend (k, t, row rest)
          | r -> r
        in
        Record (row r)
    | _ -> ty

(* A handler, of type (Fn event (Option (Fn r))): it takes window events,
   or the messages the file's page handlers and views share. It ends with
   Unit, or with a task its @s made that gives Unit. *)
let handles c env (handler : Ast.expr) ~waits ty =
  (* The fix puts @ before the handler's last form. *)
  let unrun () =
    let run text =
      match Reader.read_all text with
      | Ok [ { form = List items; _ } ] ->
          let last = (List.nth items (List.length items - 1)).span.start in
          let rest = String.sub text last (String.length text - last) in
          Some (String.sub text 0 last ^ "@" ^ rest)
      | _ -> None
    in
    Diagnostic.fail
      (Diagnostic.make Type handler.span "this handler ends with a task it doesn't run"
      |> Diagnostic.note "a task runs where @ is written before it"
      |> Diagnostic.fix (Edit (handler.span, run))
      |> Diagnostic.why "task-run-by-at")
  in
  match resolve c ty with
  | Fun ([ event ], option, _) ->
      (match resolve c option with
      | Con ("Option", [ run ]) -> (
          match resolve c run with
          | Fun ([], r, _) ->
              (* A handler that waits is a task; its value is what the task gives. *)
              let value =
                match resolve c r with Con ("Task", [ a ]) when waits -> a | r -> r
              in
              (match resolve c value with Con ("Task", _) -> unrun () | _ -> ());
              dropped c handler.span value "this handler's last line"
          | _ -> ())
      | _ -> ());
      if resolve c event <> Con (type_key env "vastra.window/Event", []) then
        messages c event handler.span
  | _ -> ()


(* A view's place: a selector, whose view gives html with the file's messages,
   or a window, whose view gives its pixels. *)
let viewed c env (place : Ast.expr) place_ty (draw : Ast.expr) draw_ty =
  let result = fresh c in
  unify c (Fun ([], result, fresh c)) draw_ty;
  match resolve c place_ty with
  | Con ("String", []) ->
      let html = type_key env "vastra.html/Html" in
      if not (Env.mem html env.types) then
        Diagnostic.fail
          (Diagnostic.make ~why:"views" Type place.span "a view in a page gives html"
          |> Diagnostic.note "require vastra.html");
      let m = fresh c in
      unify_at c (Con (html, [ m ])) result draw.span View_html;
      let plain what =
        Diagnostic.fail
          (Diagnostic.make ~why:"messages" Type draw.span
             (Printf.sprintf "this view sends a message, and here it is %s" what)
          |> Diagnostic.note
               "a message is a plain value, as :on-click Add, and a handler does the \
                rest: (on Add ...)")
      in
      (match resolve c m with
      | Fun _ -> plain "a function"
      | Con ("Task", _) -> plain "a task"
      | _ -> ());
      messages c m draw.span
  | Con (w, []) when w = type_key env "vastra.window/Window" ->
      unify_at c (vector (con "U32")) result draw.span View_pixels
  | other ->
      Diagnostic.fail
        (Diagnostic.make ~why:"views" Type place.span
           ("a view's place is a selector, like \"#app\", or a window, not a value of \
             type "
           ^ show_with (namer_of c) (zonk c other)))

(* A match, or json/encode, asks which of several types [name] holds, and nothing says. *)
let untyped c k name span =
  let name = shown c.env name in
  let asks = if k = Encodable then "`json/encode`" else "a match" in
  matching span
    (Printf.sprintf "the type of `%s` is not fully known" name)
    (Printf.sprintf
       "%s takes several types there, and a name holds one: write the type on it, as \
        %s::T"
       asks name)

let () = inferred := fun c e -> infer c e
let numbers = List.map (fun t -> con (Num.name t)) Num.all

let check ~general ~use ~disputed c (top : Ast.top) =
  let env = c.env in
  c.acts <- fresh c;
  (* A name the file sets holds one type, its open parts fixed by its uses. *)
  let changing =
    match top with
    | Def { value = { kind = Fn _; _ }; _ } -> false
    | Def { name; _ } -> Env.mem name.name env.changing
    | _ -> false
  in
  let ty =
    match top with
    | Expr e -> infer c e
    | Def { name; value; _ } when changing -> (
        let ty = binding_value c name value in
        (* It keeps the unknowns its uses fixed, except one a file [disputed],
           which it leaves behind. *)
        let left = function Unknown (u, _) when List.mem u disputed -> fresh c | t -> t in
        match Env.find_opt name.name env.vars with
        | Some { ty = old; vars = [||]; _ } -> share c ty (knowns c (map_type left old))
        | _ -> ty)
    | Def { name; value = { kind = Fn _; _ } as value; _ } ->
        (* A function may call itself; within its body its name is monomorphic.
           One used above it has the type its uses gave it. *)
        let self =
          if List.mem name.name env.waiting then
            mono (instantiate c (Env.find name.name env.vars))
          else mono (fresh c)
        in
        c.self <- Some self;
        c.naming <- Some name.name;
        calls_itself c name self value
    | Def { name; value; _ } -> binding_value c name value
    | On { handler; _ } -> infer c handler
    | View { place; draw; _ } ->
        let place_ty = infer c place in
        let draw_ty = infer c draw in
        viewed c env place place_ty draw draw_ty;
        draw_ty
    | Type _ | Native _ | Macro _ | Ns _ -> unit
  in
  let ty =
    match top with
    | Def { name; value; _ } ->
        written c (shown c.env name.name ^ "::") name.written ty value.span
    | _ -> ty
  in
  (* A native no written type told gives what it does otherwise. *)
  List.iter
    (fun (d, otherwise, (e : Ast.expr)) ->
      let f = match e.kind with Var f -> f | _ -> "" in
      unify_at c otherwise d e.span (Untold f))
    c.telling;
  (match top with On { handler; waits; _ } -> handles c env handler ~waits ty | _ -> ());
  decide ~all:true c;
  settle c;
  c.level <- 0;
  (match top with Def _ -> settle_kinds c ty | _ -> ());
  let numeric v =
    let k, asks = asks (snd (state c v)) in
    let whole a = (not a.rest) && a.value = Var v in
    let numbers a = whole a && List.for_all (fun t -> List.mem t numbers) a.takes in
    number k || List.exists numbers asks
  in
  let settled v =
    match (state c v, top) with
    | (_, Some k), _ when numeric v -> unify c (Var v) (left_open c v k)
    | (_, Some k), (Def { name = { name = n; name_span = at; _ }; _ }) ->
        let n = Option.fold (Hashtbl.find_opt c.named v) ~none:n ~some:snd in
        untyped c k n at
    | (_, Some k), (Expr e | On { handler = e; _ } | View { draw = e; _ }) ->
        let n = Option.fold (Hashtbl.find_opt c.named v) ~none:"this" ~some:snd in
        untyped c k n e.span
    | _ -> ()
  in
  (match top with
  | Def { value = { kind = Fn _; _ } as fn; _ } | Expr ({ kind = Fn _; _ } as fn) ->
      generic c fn ty
  | _ when general -> ()
  (* ...and at the top level nothing comes after to fix it: it is an Int. An
     expression can still be a function that takes several types. *)
  | Expr _ -> List.iter (fun v -> if numeric v then settled v) (told_vars c ty)
  | _ -> List.iter settled (told_vars c ty));
  (* So is a literal that meets a name's unknown, in a function too: no later
     use can change the code checked now. *)
  if not general then
    for v = 0 to Dynarray.length c.table - 1 do
      match Dynarray.get c.table v with
      | Unbound (0, k) when told k -> settled v
      (* A child of html is an element. *)
      | Unbound (0, Some (Child h)) -> unify c (Var v) h
      | _ -> ()
    done;
  (* What a match asks of a part that nothing says more of, as an empty vector's,
     the first clause that can take the value says; its numbers first. *)
  let free = quantified c ty in
  let leave numbers =
    for v = 0 to Dynarray.length c.table - 1 do
      match Dynarray.get c.table v with
      | Unbound (_, (Some (Asked _ as k) as constr))
        when number constr = numbers && not (List.mem v c.generic || List.mem v free) ->
          unify c (Var v) (left_open c v k)
      | _ -> ()
    done
  in
  if not general then leave true;
  List.iter (fun check -> check ()) (List.rev c.apart);
  if not general then leave false;
  List.iter (fun note -> note ()) c.later;
  (match top with Def { name; _ } when changing -> wait c name.name ty | _ -> ());
  if not general then
    Hashtbl.iter
      (fun v (u, owner) ->
        match (Ints.find u env.unknowns, Dynarray.get c.table v) with
        | Open _, Link t ->
            let t = kept c owner t in
            c.unknowns <- Ints.add u (Fixed (t, use)) c.unknowns
        | Open _, Unbound (_, k) -> c.unknowns <- Ints.add u (Open k) c.unknowns
        | Fixed _, _ -> ())
      c.named;
  let waiting =
    match top with
    | Def { name; _ } -> List.filter (( <> ) name.name) env.waiting
    | _ -> env.waiting
  in
  let env = { env with unknowns = c.unknowns; messages = c.messages; waiting } in
  List.iter (fun check -> check env) (List.rev c.last);
  let env = { env with undecided = c.undecided @ env.undecided } in
  let marked =
    match top with Def { name; value; _ } -> with_marks c name value ty | _ -> None
  in
  match (top, generalize ?marked c (zonk ~lazily:true c ty)) with
  (* One cell holds values of one type, like ML's ref. *)
  | Def { name; _ }, scheme when changing && Array.length scheme.vars > 0 ->
      Diagnostic.fail
        (Diagnostic.make ~why:"changing-type" Type name.name_span
           (Printf.sprintf "the type of `%s` is not fully known: %s"
              (shown c.env name.name)
              (Types.show_scheme ~plain:true ~shown:(shown c.env) scheme))
        |> Diagnostic.note
             "set! changes it, so it holds one type: give it a starting value fixing it")
  | _, scheme -> (scheme, env)

(* A function that calls itself can fail there in every way it does elsewhere, which
   is known once its lines are checked: [check] starts again with those errors. *)
let rec with_all_errors ?(errors = Hashtbl.create 1) code check =
  let copies = List.map (Ast.rename Fun.id ~unseen:true) code in
  try check errors
  with More_errors ->
    List.iter2 (fun (e : Ast.expr) (copy : Ast.expr) -> e.kind <- copy.kind) code copies;
    with_all_errors ~errors code check

(* [general]: an expression's most general type, as :type shows it without
   running it. [use]: how an error names this check, if it fixes a name's
   unknown, and [disputed], the unknowns a file fixes otherwise. Also gives
   the environment with what it fixed. *)
let rec check_expr ?(general = false) ?(disputed = []) ?opened ?trying ~platform ~use env
    top =
  let code =
    match top with
    | Ast.Def { value; _ } | Expr value | On { handler = value; _ } -> [ value ]
    | View { place; draw; _ } -> [ place; draw ]
    | Type _ | Native _ | Macro _ | Ns _ -> []
  in
  let named = ref (Hashtbl.create 1) in
  let checked errors =
    let c = { (checker ~errors ?trying ~platform env) with opened } in
    named := c.named;
    check ~general ~use ~disputed c top
  in
  try with_all_errors code checked
  with Diagnostic.Error d when opened = None -> (
    (* An error that a fixed unknown taken as open would not make disagrees
       with the use that fixed it. *)
    let fixed =
      Hashtbl.fold
        (fun _ (u, owner) found ->
          match Ints.find u env.unknowns with
          | Fixed (_, by) -> (u, owner, by) :: found
          | Open _ -> found)
        !named []
    in
    let over (u, _, _) =
      match check_expr ~general ~disputed ~opened:u ~platform ~use env top with
      | _ -> true
      | exception Diagnostic.Error _ -> false
    in
    match List.find_opt over (List.sort compare fixed) with
    | None -> raise (Diagnostic.Error d)
    | Some (u, owner, by) ->
        let name = shown env owner in
        Diagnostic.fail
          { (Diagnostic.note
             (match Env.find_opt owner env.vars with
             | Some s when Env.mem owner env.changing ->
                 Printf.sprintf "`%s` holds %s, fixed %s" name
                   (show_scheme ~plain:true ~shown:(shown env)
                      { s with ty = resolved env s.ty })
                   by
             | _ -> Printf.sprintf "the type of `%s` was fixed %s" name by)
             d) with against = Some (owner, u) })

(* Of functions that use each other, the first is checked before the others are, so its
   uses don't say every way they can fail. [tops], checked here in their order with
   [ahead] for the functions each uses above their definitions, tell it: what is known
   of each. *)
let rec errors_ahead ?(known = []) ~platform ~ahead env tops =
  let types = function
    | Ast.Type { name; params; ctors; shape } -> Some (name, params, ctors, shape)
    | _ -> None
  in
  let check env = function
    | Ast.Def ({ name; value = { kind = Fn _; _ } as value; _ } as d) as top ->
        let value = Ast.rename Fun.id ~unseen:true value in
        let scheme, env =
          check_expr ~trying:true ~platform ~use:"" (ahead known env top)
            (Def { d with value })
        in
        { env with vars = Env.add name.name scheme env.vars }
    | _ -> env
  in
  match List.fold_left check (define_types env (List.filter_map types tops)) tops with
  | _ | (exception Diagnostic.Error _) -> known
  | exception More_ahead (name, type_) ->
      let known = (name, type_) :: List.remove_assoc name known in
      errors_ahead ~known ~platform ~ahead env tops

(* The type of a value kept, as *1 is: it holds one of the types it is told. *)
let kept_as env (s : scheme) =
  let c = checker env in
  let ty = as_written c (substitute (fresh_vars c s) s.ty) in
  c.level <- 0;
  generalize c ty

(* The same type, as a redefinition keeps it. *)
let same env a b =
  let r (s : scheme) = { s with ty = resolved env s.ty } in
  Types.same (r a) (r b)

(* A macro is a function from forms to a Form, or to a (Result Form String)
   when it may reject its input. The rest parameter collects the extra forms. *)
let check_macro env (params : Ast.binding list) (rest : Ast.binding option)
    (body : Ast.expr) =
  with_all_errors [ body ] @@ fun errors ->
  let c = { (checker ~errors env) with place = Macro_body } in
  c.acts <- fresh c;
  let form = con "Form" in
  let bindings =
    List.map (fun (p : Ast.binding) -> (p.name, mono form)) params
    @ Option.to_list
        (Option.map
           (fun (r : Ast.binding) -> (r.name, mono (vector form)))
           rest)
  in
  let result = with_locals c bindings (fun () -> infer c body) in
  decide ~all:true c;
  settle c;
  (try unify c form result
   with Unify _ -> (
     try unify c (Con ("Result", [ form; str ])) result
     with Unify _ ->
       Diagnostic.fail
         (Diagnostic.make ~why:"quasiquote" Type body.span
            ("a macro must return a Form or a (Result Form String), not "
            ^ show_with (namer_of c) (zonk c result)))));
  List.iter (fun note -> note ()) c.later;
  List.iter (fun check -> check env) (List.rev c.last)
