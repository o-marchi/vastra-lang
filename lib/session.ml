(* Runs read → expand → analyze → check → evaluate on a submission. A submission
   is atomic: on any error, none of its definitions are kept.

   Functions find global names when they run (late binding), so a
   redefinition must keep every function that uses it well-typed. When a
   redefinition changes a name's type, the functions that depend on it are
   suspended; at the end of the submission each must still check with its old
   type (or have been redefined), or the submission is rejected. A value was
   computed once and is never computed again, so it keeps its type.

   Code runs against the versions of names it was checked against: a
   redefinition that keeps the type replaces the version, one that changes it
   starts a new version, under a new key, which older code never sees. *)

module Env = Map.Make (String)

type outcome =
  | Defined of { name : string; ty : string }
  | Evaluated of { value : string; ty : string }
  | Declared of string

(* A result and its type: on one line if they fit [width], or the type on a
   line of its own. *)
let typed ?width shown ty =
  match width with
  | Some w
    when String.contains shown '\n' || String.contains ty '\n'
         || Pretty.length shown + 3 + Pretty.length ty > w ->
      shown ^ "\n: " ^ ty
  | _ -> shown ^ " : " ^ ty

let outcome_to_string ?width = function
  | Defined { name; ty } -> typed ?width name ty
  | Evaluated { value; ty } -> typed ?width value ty
  | Declared text -> text

(* What the session keeps about a definition, to re-check and export it. [at]
   is the file and line that define it, or None for the prompt. *)
type definition = {
  top : Ast.top;
  deps : string list;
  text : string;
  source : string; (* the submission the spans in top refer to *)
  user : bool;
  at : (string * int) option;
}

type suspension = {
  name : string;
  cause : string;
  cause_span : Reader.span;
  old : Types.scheme;
}

type macro = { run : Value.t; params : int; rest : bool; module_ : string option }

type state = {
  env : Infer.env;
  values : Value.t ref Env.t; (* cells, by key: see [key] *)
  versions : int Env.t; (* names whose type a redefinition has changed *)
  defs : definition Env.t;
  order : string list; (* first definitions first *)
  suspended : suspension list;
  macros : macro Env.t;
  loaded : string list; (* modules *)
  only : string list Env.t;
      (* the platforms that have what not all do: a module, as "vastra.js/", a name
         it imports, and an OCaml value it names *)
  changers : string list Env.t; (* each file's names its code set!s *)
  hands : int list Env.t; (* the arguments that each macro changes *)
  handled : (string option * Ast.pattern) list;
      (* the patterns of the page's handlers, in order, and where they come from *)
  ahead : string list; (* the names the forms being run define further down *)
  scopes : Infer.scope Env.t; (* what each module's code calls others *)
  own : (string * string option) Env.t;
      (* the names macros wrote in the form being analyzed: what each means where it
         isn't one of the macro's own, and the module that says so *)
}

type t = {
  mutable state : state;
  globals : Value.t ref Env.t ref; (* what running code sees *)
  mutable undo : (Value.t ref * Value.t) list; (* cells this submission replaced *)
  mutable trusted : bool; (* the prelude and the standard library may declare natives *)
  mutable run_tasks : bool; (* run top-level tasks (REPL, programs), or just show them *)
  base_dir : string; (* where user modules are found *)
  mutable platform : string; (* "native", or "js" in the browser *)
  mutable trace : (Ast.top * outcome * bool) list option;
      (* when set: every top-level form, its outcome, and whether the program shows
         it (not the prelude's or a required module's), newest first; for Compile *)
  mutable check_only : bool; (* check, but do not evaluate values or expressions *)
  mutable checks_first : bool; (* evaluate them once all of the program is checked *)
  mutable waiting : (string * (unit -> unit)) list;
      (* what those would evaluate, newest first, by the name each defines *)
  mutable definitions_only : bool; (* check top-level expressions, do not run them *)
  mutable elsewhere : bool;
      (* with check_only: the program runs elsewhere, a page that runs it printed,
         so an expression's task is shown as what it gives and its type is kept
         for *1, as it would run here *)
  mutable loading : string list; (* the modules being loaded, the innermost first *)
  mutable aside : bool;
      (* the one being loaded is the other platform's: it is checked, and is not in
         the program *)
  mutable splits : bool; (* whether the code checked so far has a platform in it *)
  mutable acts : bool; (* whether an expression checked since acts, or runs a task *)
  mutable expressions : (string option * string) list;
      (* the text of the user's top-level expressions in the last accepted submission,
         each with the file it is in (None at the prompt) *)
  mutable file : (string * string) option;
      (* the file the forms being run come from, its name and source; None at the prompt *)
  mutable source : string; (* the source the forms being run come from *)
  mutable changed : string list; (* names the last submission gave a new type *)
  mutable declared : string list; (* the types this submission defined *)
  mutable defined : (string * int) list;
      (* the names this submission defined, with their lines: one each *)
  mutable handlers : Value.handler list; (* what this submission's on forms gave *)
  mutable views : Value.view list; (* and its view forms *)
  mutable ons : (Ast.expr * Reader.span) list; (* and its page handlers, with spans *)
  mutable sends : Reader.span option; (* a view of the file's that sends messages *)
  mutable window : bool; (* whether the last on checked takes window events *)
  mutable restarted : string list; (* values a save started again *)
  mutable fresh : string list;
      (* what a save defined anew: the values it started again, and the functions
         whose lines changed *)
  mutable disputed : int list; (* the names' unknowns a file fixes otherwise *)
  mutable notes : string list; (* what a change of type reset *)
  mutable why : string option; (* the last error's rule, for :why *)
  mutable results : (Value.t * Types.scheme) list;
      (* what the last submission's top-level expressions gave, for *1 *)
  mutable width : int option; (* to lay results out for, in a terminal *)
  worked : (string, Copies.global) Hashtbl.t; (* what each global does, for copies *)
  mutable copies : (string * int * string) list;
      (* with trace: where the program's files copy a vector or a map: the file,
         the line, and what is copied and why *)
  mutable noted : (string option * (again:bool -> bool)) list;
      (* the program's forms, newest first, by the name each defines, to work
         out copies in again *)
  mutable shares : (string * (string list * string) list) list;
      (* for each name of a file's state, the keys to what its value may share, and why *)
}

let with_scope st (scope : Infer.scope) =
  let left = st.env.scope in
  let scopes = Env.add (Option.value left.module_ ~default:"") left st.scopes in
  { st with env = { st.env with scope }; scopes }

let defined st q =
  List.mem q st.ahead || Env.mem q st.env.vars || Env.mem q st.macros
  || Env.mem q st.env.types
  || Env.mem q st.env.ctors || Env.mem q st.env.suspended

(* The global a name refers to: alias/x is x in the aliased module; a plain x
   is the current module's own, a referred name, or a core name. [own] is the
   name being defined, which is the module's even before it exists. *)
let resolve ?own st name =
  match String.index_opt name '/' with
  | _ when Env.mem name st.own -> fst (Env.find name st.own)
  | _ when String.starts_with ~prefix:"^" name ->
      (* ^map is the core's par/map; a name with none stays, and Infer says so. *)
      let parallel = "par/" ^ String.sub name 1 (String.length name - 1) in
      if defined st parallel then parallel else name
  | Some i when i > 0 && i < String.length name - 1 -> (
      match List.assoc_opt (String.sub name 0 i) st.env.scope.aliases with
      | Some m -> m ^ String.sub name i (String.length name - i)
      | None -> name)
  | _ -> (
      match st.env.scope.module_ with
      | Some m when own = Some name || defined st (m ^ "/" ^ name) -> m ^ "/" ^ name
      | _ -> Option.value (List.assoc_opt name st.env.scope.refers) ~default:name)

let qualify st name =
  match st.env.scope.module_ with Some m -> m ^ "/" ^ name | None -> name

(* A name as you would type it here. *)
let short st = Infer.shown st.env

(* A type as shown here, its unknowns as their uses fixed them. *)
let show st ?width ?col (scheme : Types.scheme) =
  Types.show_scheme ~shown:(short st) ?width ?col
    { scheme with ty = Infer.resolved st.env scheme.ty }

(* How an error names a form that fixed a name's unknown: where it is in
   its file, or as typed at the prompt. *)
let use st (top : Ast.top) text = function
  | Some (file, line) -> Printf.sprintf "at %s:%d" file line
  | None -> (
      match top with
      | Def { name; _ } -> Printf.sprintf "by `%s`" (short st name.name)
      | _ -> "by " ^ text)

(* A name changes only in its own file, since what changes is found by
   reading each file's own code, its macros' too. The prompt changes any name. A
   macro's change that [changing] didn't find is refused. *)
let own_changes s st (top : Ast.top) =
  let unseen (e : Ast.expr) used n =
    let counts =
      match top with
      | On _ | Def { value = { kind = Fn _; _ }; _ } -> true
      | _ -> s.file <> None
    in
    counts && e.origin <> None && List.mem n used
    && not (Env.mem (resolve st n) st.env.changing)
  in
  let rec go used (e : Ast.expr) =
    (match (e.kind, s.file) with
    | Change { target = { kind = Var n; span; _ }; _ }, Some (file, _) -> (
        let q = resolve st n in
        let theirs =
          match Env.find_opt n st.own with
          | Some (_, Some m) -> String.starts_with ~prefix:(m ^ "/") q
          | _ -> false
        in
        match Option.bind (Env.find_opt q st.defs) (fun d -> d.at) with
        | Some (owner, line) when owner <> file && not theirs ->
            Diagnostic.fail
              (Diagnostic.make ~why:"set-names" Type span
                 (Printf.sprintf "`%s` changes only in its own file" (short st q))
              |> Diagnostic.note (Printf.sprintf "it is defined at %s:%d" owner line)
              |> Diagnostic.note "call one of that file's functions to change it")
        | _ -> ())
    | _ -> ());
    (match e.kind with
    | Change { target = { kind = Var n; span; _ }; _ } when unseen e used n ->
        Diagnostic.fail
          (Diagnostic.make ~why:"macro-names" Type span
             (Printf.sprintf "`%s` changes `%s`, and the names around it can't tell"
                (Option.get e.origin) (short st (resolve st n)))
          |> Diagnostic.note
               "a macro changes a parameter of its own, where its ` says so: (macro \
                bump [name] `(set! ~name (+ ~name 1)))")
    | _ -> ());
    List.iter (go used) (Ast.children e)
  in
  let all e = go (Ast.references e) e in
  match top with
  | Def { value = e; _ } | Expr e | On { handler = e; _ } -> all e
  | View v -> List.iter all [ v.place; v.draw ]
  | _ -> ()

(* Where running code finds a global: its name, then a number for each version. *)
let key st name =
  match Env.find_opt name st.versions with
  | Some v -> name ^ " " ^ string_of_int v
  | None -> name

(* Where [top], checked, copies vectors and maps, worked out before it runs.
   The program's forms are kept, to be worked out again when one changes
   what the others found: a function's summary, as when it is defined again,
   or what the state shares, which every form reads, as handlers run in any
   order. *)
let rec note_copies ?from s st (top : Ast.top) =
  let changing = st.env.changing in
  let source, trusted, file =
    match from with
    | Some (d : definition) -> (d.source, not d.user, Option.map fst d.at)
    | None -> (s.source, s.trusted, Option.map fst s.file)
  in
  let file = Option.value file ~default:"" and aside = s.aside in
  (* Gives whether it changed what the forms found; [again], on a pass over
     all of them, where each summary only grows, so the passes end. *)
  let work ~again =
    let global x = Option.value (Hashtbl.find_opt s.worked x) ~default:Copies.Held in
    let shared x = Option.value (List.assoc_opt x s.shares) ~default:[] in
    let state x = if Env.mem x changing then Some (shared x) else None in
    let text (at : Reader.span) = String.sub source at.start (at.stop - at.start) in
    let line = Diagnostic.line source in
    let keys x =
      let of_type (s : Types.scheme) = Infer.keys st.env (Infer.resolved st.env s.ty) in
      Option.fold (Env.find_opt x st.env.vars) ~none:[] ~some:of_type
    in
    let found, worked, shares, refused =
      Copies.top ~global ~state ~keys ~key:(key st) ~line ~text top
    in
    (match refused with
    | (at, why, first) :: _ ->
        let before x =
          Printf.sprintf
            "`%s` is read before the wait, as it comes before the @: name what the @ \
             gives on a line before"
            x
        in
        Diagnostic.make ~why:"buffers" Type at why
        |> Option.fold first ~none:Fun.id ~some:(fun x -> Diagnostic.note (before x))
        |> Diagnostic.fail
    | [] -> ());
    let changed = ref false in
    Option.iter
      (fun (n, w) ->
        let w =
          match Hashtbl.find_opt s.worked n with
          | Some (Copies.Worked was) when again -> Copies.join was w
          | _ -> w
        in
        (match Hashtbl.find_opt s.worked n with
        | Some (Copies.Worked was) when was <> w -> changed := true
        | _ -> ());
        Hashtbl.replace s.worked n (Copies.Worked w))
      worked;
    (* What is under keys already there is held as they are. *)
    let rec under q p =
      match (q, p) with
      | [], _ -> true
      | k :: q, k' :: p -> k = k' && under q p
      | _ -> false
    in
    List.iter
      (fun (x, p, why) ->
        let had = shared x in
        if not (List.exists (fun (q, _) -> under q p) had) then (
          changed := true;
          s.shares <-
            (x, List.sort compare ((p, why) :: had)) :: List.remove_assoc x s.shares))
      shares;
    let listed (c : Copies.listed) = (file, line c.at.start, c.says) in
    if not (trusted || aside) then s.copies <- List.map listed found @ s.copies;
    !changed
  in
  match top with
  | Native { name; _ } ->
      Option.iter
        (fun (sc : Types.scheme) -> Hashtbl.replace s.worked name.name (Typed sc.ty))
        (Env.find_opt name.name st.env.vars)
  | _ when trusted -> ignore (work ~again:false)
  | _ ->
      let name = match top with Def d -> Some d.name.name | _ -> None in
      (* A copy of a buffer refuses the form, and what was found before stays. *)
      let noted = s.noted and worked = Hashtbl.copy s.worked and shares = s.shares in
      let copies = s.copies in
      try
        let changed = work ~again:false in
        (* A definition again takes the place of the one before. *)
        let others = List.filter (fun (n, _) -> n = None || n <> name) s.noted in
        s.noted <- (name, work) :: others;
        if changed then settle s
      with Diagnostic.Error _ as refused ->
        s.noted <- noted;
        Hashtbl.reset s.worked;
        Hashtbl.iter (Hashtbl.replace s.worked) worked;
        s.shares <- shares;
        s.copies <- copies;
        raise refused

(* The program's forms, worked out again until none changes what they found,
   their summaries from nothing. *)
and settle s =
  List.iter (fun (n, _) -> Option.iter (Hashtbl.remove s.worked) n) s.noted;
  let rec pass tries =
    s.copies <- [];
    let changed =
      List.fold_left (fun c (_, work) -> work ~again:true || c) false (List.rev s.noted)
    in
    if changed && tries > 0 then pass (tries - 1)
  in
  pass 20

(* The copies the program's files place, as `vastra build` lists them. *)
let copy_list s =
  List.map
    (fun (file, line, says) -> Printf.sprintf "%s:%d  %s" file line says)
    (List.sort_uniq compare s.copies)

(* [top] checked, and the session with what it fixed of the names' types. *)
let checked s st top text (span : Reader.span) =
  let line (file, source) = (file, Diagnostic.line source span.start) in
  let at = Option.map line s.file in
  (Infer.definition :=
     fun f ->
       match Env.find_opt f st.defs with
       | Some { top = Def { value; _ }; source; _ } -> Some (value, source = s.source)
       | _ -> None);
  let scheme, env =
    Infer.check_expr ~disputed:s.disputed ~platform:s.platform
      ~use:(use st top text at) st.env top
  in
  note_copies s { st with env } top;
  (scheme, { st with env })

let resolve_type ?own st = Ast.rename_type (resolve ?own st)

(* What makes a request: the type written on its let decodes the answer's body. *)
let requests =
  List.map (( ^ ) "vastra.http/") [ "request"; "get"; "post"; "put"; "patch"; "delete" ]

(* Calls are folded here, before type checking, because only resolved
   names tell the core's + from a module's own or one redefined at the prompt;
   locals are left alone by Ast.rename. *)
let operator st (call : Ast.expr) =
  match call.kind with
  | Call { func = { kind = Var f; _ }; _ }
    when List.mem f requests && st.env.scope.module_ <> Some "vastra.http" ->
      let decoded = Ast.fresh call.span (Var "vastra.http/decoded*") in
      Ast.fresh call.span (Call { func = decoded; args = [ call ] })
  | Call { func = { kind = Var op; _ }; _ } when List.mem op Analyze.operators -> (
      match Env.find_opt op st.defs with
      | Some { user = true; _ } -> call
      | _ -> Analyze.operator op call)
  | _ -> call

let resolve_top st (top : Ast.top) : Ast.top =
  let named (b : Ast.binding) =
    { b with name = qualify st b.name; written = Option.map (resolve_type st) b.written }
  in
  let call = operator st in
  match top with
  | Def { name; doc; value } ->
      let value = Ast.rename (resolve ~own:name.name st) ~call value in
      Def { name = named name; doc; value }
  | Expr e -> Expr (Ast.rename (resolve st) ~call e)
  | Macro m ->
      let bound =
        List.map (fun (b : Ast.binding) -> b.name) (m.params @ Option.to_list m.rest)
      in
      Macro
        { m with name = named m.name; body = Ast.rename (resolve st) ~call ~bound m.body }
  | Type { name; params; ctors; shape } ->
      let ctor (c : Ast.ctor) =
        {
          c with
          ctor_name = qualify st c.ctor_name;
          fields = List.map (resolve_type ~own:name.name st) c.fields;
        }
      in
      let shape = Option.map (resolve_type ~own:name.name st) shape in
      Type { name = named name; params; ctors = List.map ctor ctors; shape }
  | Native n -> Native { n with name = named n.name; ty = resolve_type st n.ty }
  | On o -> On { o with handler = Ast.rename (resolve st) ~call o.handler }
  | View v ->
      View
        {
          v with
          place = Ast.rename (resolve st) ~call v.place;
          draw = Ast.rename (resolve st) ~call v.draw;
        }
  | Ns _ -> top

let constructor_value name arity =
  if arity = 0 then Value.Ctor (name, [])
  else Value.Builtin { builtin_name = name; run = (fun args -> Value.Ctor (name, args)) }

let new_version st name =
  let v = 1 + Option.value (Env.find_opt name st.versions) ~default:0 in
  { st with versions = Env.add name v st.versions }

(* A definition's value as it runs: a function calls itself in its new version;
   a value refers to the version it replaces. *)
let running ?call before after (value : Ast.expr) =
  Ast.rename ?call (key (match value.kind with Fn _ -> after | _ -> before)) value

(* A call that may stop the program, given what a built one, which has no source,
   says of its place. *)
let placed s (e : Ast.expr) =
  match e.kind with
  | Call { func = { kind = Var "result/or-stop"; _ } as func; args } ->
      let origin = Option.fold ~none:"" ~some:fst s.file in
      let d = Diagnostic.make Runtime e.span "" in
      let place = Diagnostic.place ~on_screen:(s.file = None) d s.source origin in
      { e with kind = Call { func; args = args @ [ Ast.fresh e.span (Str place) ] } }
  | _ -> e

(* The top-level form as it runs, with keys: what `vastra build` compiles. *)
let ran s before after : Ast.top -> Ast.top =
  let call = placed s in
  function
  | Def ({ name; value; _ } as d) ->
      Def
        {
          d with
          name = { name with name = key after name.name };
          value = running ~call before after value;
        }
  | Expr e -> Expr (Ast.rename ~call (key before) e)
  | On o -> On { o with handler = Ast.rename ~call (key before) o.handler }
  | View v ->
      let keyed = Ast.rename ~call (key before) in
      View { v with place = keyed v.place; draw = keyed v.draw }
  | top -> top

(* Gives the runtime the handlers and views an accepted submission made:
   a file's replace those it made before, and a view replaces the one of its
   place. A submission whose task waits gives them before it ends too. *)
let install s file =
  let mine at = at <> None && at = file in
  if s.handlers <> [] || s.views <> [] || file <> None then (
    let kept (h : Value.handler) = not (mine h.from || List.memq h s.handlers) in
    Value.handlers := List.filter kept !Value.handlers @ s.handlers;
    let replaced (v : Value.view) =
      mine v.at
      || List.exists (fun (w : Value.view) -> Value.same_place v.place w.place) s.views
    in
    Value.views := List.filter (fun v -> not (replaced v)) !Value.views @ s.views)

let evaluator s span =
  let ev = { Eval.depth = 0; globals = s.globals } in
  Eval.source := Some (Option.fold ~none:"repl" ~some:fst s.file, s.source);
  (Value.apply := fun f args -> Eval.apply ev f args span);
  (* While a top-level task waits, events reach the handlers so far. *)
  (Eval.waiting := fun () -> install s (Option.map fst s.file));
  ev

(* A definition from the prompt leaves it where a file defines it: the file
   still owns its types. *)
let remember s st name top text deps (span : Reader.span) =
  let order = if Env.mem name st.defs then st.order else st.order @ [ name ] in
  let at =
    match s.file with
    | Some (file, source) -> Some (file, Diagnostic.line source span.start)
    | None -> Option.bind (Env.find_opt name st.defs) (fun d -> d.at)
  in
  {
    st with
    defs =
      Env.add name
        { top; deps; text; source = s.source; user = not s.trusted; at }
        st.defs;
    order;
  }

(* At the prompt, a type that a file defines changes only in that file. *)
let owned s st what name span notes =
  match (s.file, Option.bind (Env.find_opt name st.defs) (fun d -> d.at)) with
  | None, Some (file, line) ->
      Diagnostic.fail
        (List.fold_left
           (fun d n -> Diagnostic.note n d)
           (Diagnostic.make ~why:"redefinition" Type span
              (Printf.sprintf "%s `%s` changes only in its file" what (short st name)))
           (Printf.sprintf "it is defined at %s:%d" file line :: notes))
  | _ -> ()

(* A name has one definition in a file, or in one submission at the prompt. *)
let once s st (name : Ast.binding) =
  (match List.assoc_opt name.name s.defined with
  (* _ names what isn't wanted, as often as it comes. *)
  | Some _ when short st name.name = "_" -> ()
  | Some line ->
      Diagnostic.fail
        (Diagnostic.make ~why:"defined-once" Name name.name_span
           (Printf.sprintf "`%s` is already defined, at line %d" (short st name.name)
              line)
        |> Diagnostic.note
             "a name has one definition in a file, or in one submission at the prompt")
  | None -> ());
  s.defined <- (name.name, Diagnostic.line s.source name.name_span.start) :: s.defined

let set_value s st name scheme value =
  let values =
    match Env.find_opt (key st name) st.values with
    | Some cell ->
        (* In place, so stored functions see it too. *)
        s.undo <- (cell, !cell) :: s.undo;
        cell := value;
        st.values
    | None -> Env.add (key st name) (ref value) st.values
  in
  s.globals := values;
  {
    st with
    env =
      {
        st.env with
        vars = Env.add name scheme st.env.vars;
        suspended = Env.remove name st.env.suspended;
      };
    values;
    suspended = List.filter (fun (x : suspension) -> x.name <> name) st.suspended;
  }

(* Suspend every function that depends on [cause], or on the names it [uses]
   (a type's constructors), directly or not. *)
let suspend ?(uses = []) st cause cause_span =
  (* A named map stands for its map, so code that writes it depends on the
     types in it too. Two maps can name each other after a redefinition. *)
  let through = ref [] in
  let rec go st name =
    Env.fold
      (fun d (def : definition) st ->
        let fn =
          match def.top with Def { value = { kind = Fn _; _ }; _ } -> true | _ -> false
        and map = match def.top with Type { shape = Some _; _ } -> true | _ -> false in
        if fn && List.mem name def.deps && Env.mem d st.env.vars then
          let x = { name = d; cause; cause_span; old = Env.find d st.env.vars } in
          (* Only for new code: running code keeps its value. *)
          let st =
            {
              st with
              env =
                {
                  st.env with
                  vars = Env.remove d st.env.vars;
                  suspended = Env.add d cause st.env.suspended;
                };
              suspended = st.suspended @ [ x ];
            }
          in
          go st d
        else if map && List.mem name def.deps && not (List.mem d !through) then (
          through := d :: !through;
          go st d)
        else st)
      st.defs st
  in
  List.fold_left go st (cause :: uses)

(* Does [v], made as a [was] if known, fit [ty]? Values carry their keys and
   constructors, so this looks at them. A function, or any value whose type
   says nothing of its shape, fits only where its type did not change. *)
let rec fits (env : Infer.env) (v : Value.t) was (ty : Types.t) =
  was = Some ty
  ||
  match (ty, v) with
  | Con ("Int", []), Int _
  | Con ("Float", []), Float _
  | Con ("String", []), Str _
  | Con ("Bool", []), Bool _
  | Con ("Unit", []), Unit ->
      true
  | Con (name, []), Fixed (f, _) -> name = Num.name (Fixed f)
  | Unknown (u, _), _ -> (
      match Infer.Ints.find u env.unknowns with
      | Fixed (t, _) -> fits env v was t
      | Open _ -> false)
  | Con (("Vector" | "Buffer"), [ e ]), Vector vs ->
      let was =
        match was with Some (Con (("Vector" | "Buffer"), [ w ])) -> Some w | _ -> None
      in
      Array.for_all (fun v -> fits env v was e) vs
  | Record row, Record fields ->
      let types = Types.fields row in
      let was = match was with Some (Record w) -> Types.fields w | _ -> [] in
      List.length types = Array.length fields
      && List.for_all
           (fun (k, t) ->
             match Value.at_key k fields with
             | Some v -> fits env v (List.assoc_opt k was) t
             | None -> false)
           types
  | Con (name, args), Ctor (c, vs) -> (
      match Option.bind (Infer.Env.find_opt name env.types) (fun d -> List.assoc_opt c d.ctors) with
      | Some fields when List.length fields = List.length vs ->
          let args = Array.of_list args in
          List.for_all2 (fun f v -> fits env v None (Infer.substitute args f)) fields vs
      | _ -> false)
  | _ -> false

(* What a name keeps when its type changes from [was] to [ty]: records
   key by key, any other value whole if it fits, and the rest from its new
   starting value [start]. Also gives the paths of keys reset, [] for all. *)
let rec keep env (old : Value.t) was ty (start : Value.t) =
  match (was, ty, old, start) with
  | Types.Record w, Types.Record t, Record olds, Record starts when was <> ty ->
      let kept =
        List.map
          (fun (k, s) ->
            match (List.assoc_opt k (Types.fields w), List.assoc_opt k (Types.fields t)) with
            | Some w, Some t ->
                let v, reset = keep env (Option.get (Value.at_key k olds)) w t s in
                ((k, v), List.map (fun path -> k :: path) reset)
            | _ -> ((k, s), []))
          (Array.to_list starts)
      in
      (Value.Record (Array.of_list (List.map fst kept)), List.concat_map snd kept)
  | _ -> if fits env old (Some was) ty then (old, []) else (start, [ [] ])

(* What the REPL says of a name that kept what fits. *)
let reset_note name = function
  | [] -> []
  | [ [] ] -> [ Printf.sprintf "note: `%s` changed type: it starts again from its new value" name ]
  | paths ->
      let path p = String.concat " " (List.map (( ^ ) ":") p) in
      [
        Printf.sprintf "note: `%s` changed type: %s start%s again from its new value" name
          (String.concat ", " (List.map path paths))
          (if List.length paths = 1 then "s" else "");
      ]

(* Runs macro [m] on the forms of a use, giving the code it expands to. *)
let call_macro s (m : macro) name (items : Reader.node list) span =
  let args = List.tl items in
  let n = List.length args in
  if n < m.params || ((not m.rest) && n > m.params) then (
    let written =
      match m.run with
      | Closure { lambda; _ } ->
          let names = List.map (fun (b : Ast.binding) -> b.name) lambda.params in
          String.concat " " (name :: names) ^ if m.rest then " ..." else ""
      | _ -> name
    in
    Diagnostic.fail
      (Diagnostic.make ~why:"arity" Syntax span
         (Printf.sprintf "`%s` expects %s%s, but was given %d" name
            (Diagnostic.plural m.params "form")
            (if m.rest then " or more" else "")
            n)
      |> Diagnostic.note (Printf.sprintf "it is written (%s)" written)));
  let form n = Value.Form n in
  let fixed = List.filteri (fun i _ -> i < m.params) args in
  let extra = List.filteri (fun i _ -> i >= m.params) args in
  let args =
    List.map form fixed
    @ if m.rest then [ Value.Vector (Array.of_list (List.map form extra)) ] else []
  in
  let ev = { Eval.depth = 0; globals = s.globals } in
  (Value.apply := fun f args -> Eval.apply ev f args span);
  incr Value.gensyms;
  Value.site := Some (name, span, { module_ = m.module_; use = !Value.gensyms });
  let result =
    Fun.protect
      ~finally:(fun () -> Value.site := None)
      (fun () -> Eval.apply ev m.run args span)
  in
  match result with
  | Form n | Ctor ("Ok", [ Form n ]) -> n
  | Ctor ("Err", [ Str text ]) ->
      (* The first line is the message, the others are notes. *)
      let message, notes =
        match String.split_on_char '\n' text with
        | m :: notes -> (m, notes)
        | [] -> (text, [])
      in
      Diagnostic.fail
        (List.fold_left
           (fun d n -> Diagnostic.note n d)
           (Diagnostic.make ~why:"form" Syntax span message)
           notes)
  | _ ->
      Eval.internal span ("the macro " ^ name ^ " returned something that is not a Form")

(* The module a file declares, in its first form. *)
let module_of (nodes : Reader.node list) =
  match nodes with
  | { form = List ({ form = Symbol "ns"; _ } :: { form = Symbol m; _ } :: _); _ } :: _ ->
      Some m
  | _ -> None

(* The names in a pattern, or in a function's parameters. *)
let rec names_in (n : Reader.node) =
  match n.form with
  | Symbol x -> [ x ]
  | List [ { form = Symbol "::"; _ }; named; _ ] -> names_in named
  | List items | Vector items -> List.concat_map names_in items
  | Map entries -> List.concat_map (fun (_, v) -> names_in v) entries
  | _ -> []

(* The names a file's code set!s, and where, which a plain function
   cannot read. They are found before the file runs, so a function written
   above the change is refused too. At the prompt only functions and handlers
   count: a set! typed there is a redefinition. *)
let changing st file source (nodes : Reader.node list) =
  let module_ = module_of nodes in
  let qualify n =
    match module_ with Some m when not (String.contains n '/') -> m ^ "/" ^ n | _ -> n
  in
  let macros =
    let macro (n : Reader.node) =
      match n.form with
      | List ({ form = Symbol "macro"; _ } :: { form = Symbol m; _ } :: _) ->
          Some (qualify m, n)
      | _ -> None
    in
    List.filter_map macro nodes
  in
  let changes hands = function
    | "set!" | "update!" -> [ 0 ]
    | name ->
        let known q = Env.find_opt q hands in
        let q = qualify name in
        Option.value (if known q = None then known (resolve st name) else known q)
          ~default:[]
  in
  (* A macro may use one further down. *)
  let rec worked_out hands =
    let work found (m, node) =
      Env.add m (Expand.changes_of ~changes:(changes hands) node) found
    in
    let next = List.fold_left work hands macros in
    if Env.equal ( = ) next hands then hands else worked_out next
  in
  let hands =
    worked_out (List.fold_left (fun hands (m, _) -> Env.add m [] hands) st.hands macros)
  in
  let found = ref [] in
  let note where x (n : Reader.node) =
    let line = Diagnostic.line source n.span.start in
    match where with
    | Some at -> found := (qualify x, Printf.sprintf "%s, line %d" at line) :: !found
    | None when file <> None ->
        found := (qualify x, Printf.sprintf "at line %d" line) :: !found
    | None -> ()
  in
  let params (rest : Reader.node list) =
    let is_params (n : Reader.node) =
      match n.form with
      | Vector _ | List ({ form = Symbol "::"; _ } :: _) -> true
      | _ -> false
    in
    Option.fold ~none:[] ~some:names_in (List.find_opt is_params rest)
  in
  (* [own]: the names the function gives where [n] is, which its lines change. *)
  let rec scan where own (n : Reader.node) =
    match n.form with
    | List ({ form = Symbol ("fn" | "macro"); _ } :: { form = Symbol f; _ } :: rest) ->
        lines (Some ("in `" ^ f ^ "`")) (params rest @ own) rest
    | List ({ form = Symbol "fn"; _ } :: rest) ->
        lines where (params rest @ own) rest
    | List ({ form = Symbol "on"; _ } :: pattern :: rest) ->
        lines (Some "in a handler") (names_in pattern @ own) rest
    | List ({ form = Symbol ("match" | "later"); _ } :: value :: clauses) ->
        scan where own value;
        List.iter (clause where own) clauses
    | List ({ form = Symbol (("with" | "par/let") as word); _ }
        :: { form = Vector steps; _ } :: rest) ->
        let given = steps_ where own steps in
        let of_error c = word = "with" && not (Analyze.is_ok c) in
        List.iter (fun c -> clause where (if of_error c then own else given) c) rest
    | List ({ form = Symbol "do"; _ } :: items) | Vector items -> lines where own items
    | List items ->
        let change args i =
          match List.nth_opt args i with
          | Some { Reader.form = Symbol x; _ } when not (List.mem x own) -> note where x n
          | _ -> ()
        in
        (match items with
        | { form = Symbol head; _ } :: args ->
            List.iter (change args) (changes hands head)
        | _ -> ());
        List.iter (scan where own) items
    | Map entries -> List.iter (fun (_, v) -> scan where own v) entries
    | _ -> ()
  and lines where own = function
    | [] -> ()
    | line :: more ->
        scan where own line;
        let named =
          match line.form with
          | List ({ form = Symbol ("let" | "fn"); _ } :: n :: _) -> names_in n
          | _ -> []
        in
        lines where (named @ own) more
  and steps_ where own = function
    | name :: value :: more ->
        scan where own value;
        steps_ where (names_in name @ own) more
    | _ -> own
  and clause where own (c : Reader.node) =
    match c.form with
    | Vector (p :: rest) when not (Analyze.is_condition p || Analyze.is_name p) ->
        lines where (names_in p @ own) rest
    | _ -> scan where own c
  in
  List.iter (scan None []) nodes;
  (* A file's set replaces what it found before; the prompt's adds up. *)
  let before =
    Option.value (Option.bind file (fun f -> Env.find_opt f st.changers)) ~default:[]
  in
  let file = Option.value file ~default:"" in
  let kept = List.fold_left (fun m n -> Env.remove n m) st.env.changing before in
  (* The first change of each name says where. *)
  let changing = List.fold_left (fun m (n, at) -> Env.add n at m) kept !found in
  {
    st with
    env = { st.env with changing };
    hands;
    changers =
      (let prompt = Option.value (Env.find_opt "" st.changers) ~default:[] in
       Env.add file (List.map fst !found @ if file = "" then prompt else []) st.changers);
  }

(* What a top-level form defines that may be used above it: a
   function, or a type and its constructors. *)
let hoisted (node : Reader.node) =
  let upper (n : Reader.node) =
    match n.form with
    | (Symbol c | List ({ form = Symbol c; _ } :: _)) when Analyze.is_upper c -> [ c ]
    | _ -> []
  in
  match node.form with
  | List ({ form = Symbol "fn"; _ } :: { form = Symbol f; _ } :: _) -> [ f ]
  | List ({ form = Symbol ("type" | "enum"); _ } :: name :: rest) ->
      upper name @ List.concat_map upper rest
  | _ -> []

(* The name a top-level let defines: it is known from its line on. *)
let let_name (node : Reader.node) =
  match node.form with
  | List ({ form = Symbol "let"; _ } :: { form = Symbol x; _ } :: _)
  | List
      ({ form = Symbol "let"; _ }
      :: { form = List [ { form = Symbol "::"; _ }; { form = Symbol x; _ }; _ ]; _ }
      :: _) ->
      Some x
  | _ -> None

(* The global names a form uses. *)
let uses (top : Ast.top) =
  match top with
  | Def { name; value; _ } ->
      List.concat_map Ast.type_uses (Option.to_list name.written) @ Ast.uses value
  | Expr e | On { handler = e; _ } -> Ast.uses e
  | View v -> Ast.uses v.place @ Ast.uses v.draw
  | Macro m -> Ast.uses m.body
  | Type { ctors; shape; _ } ->
      List.concat_map Ast.type_uses
        (Option.to_list shape @ List.concat_map (fun (c : Ast.ctor) -> c.fields) ctors)
  | Native { ty; _ } -> Ast.type_uses ty
  | Ns _ -> []

let refers top =
  List.sort_uniq compare (List.map (fun (u : Ast.use) -> u.used) (uses top))

(* Where [name] is used in [e], to point at. *)
let rec use_of name (e : Ast.expr) =
  match e.kind with
  | Var n when n = name -> Some e.span
  | _ -> List.find_map (use_of name) (Ast.children e)

(* Whether the code being analyzed is in a file, or a submission, that gives [name] a
   value. A file saved again is read without what it gave before, and without what was
   typed at the prompt. *)
let gives s st name =
  let q = resolve st name in
  (List.mem q st.ahead && not s.trusted)
  || Env.mem q st.only
  ||
  match Env.find_opt q st.defs with
  | Some { user = true; at; _ } ->
      let from = Option.map fst at and here = Option.map fst s.file in
      here = None || (from <> None && from <> here)
  | _ -> false

(* What [name] is in the code of [module_]. *)
let meant st module_ name =
  if module_ = st.env.scope.module_ then resolve st name
  else
    let scope = Env.find (Option.value module_ ~default:"") st.scopes in
    resolve { st with env = { st.env with scope } } name

(* What a top-level form gives the file: its name, and an enum's constructors. *)
let given_names (node : Reader.node) =
  let rec name (n : Reader.node) =
    match n.form with
    | List [ { form = Symbol "::"; _ }; n; _ ] | List (n :: _) -> name n
    | Symbol _ -> Some n
    | _ -> None
  in
  match node.form with
  | List ({ form = Symbol "enum"; _ } :: names) -> List.filter_map name names
  | List ({ form = Symbol ("let" | "fn" | "macro" | "type"); _ } :: n :: _) ->
      Option.to_list (name n)
  | _ -> []

(* The names macros wrote in [node], each as only that use of the macro has it: a let or
   a parameter gives such a name to the macro's code alone, and any other means what it
   does where the macro is written. *)
let own_names st (node : Reader.node) =
  let given = given_names node and here = st.env.scope.module_ in
  let owned (n : Reader.node) = n.mark <> None && n.form <> Symbol "_" in
  let refused (n : Reader.node) =
    let name = Reader.to_source n in
    Diagnostic.fail
      (Diagnostic.make ~why:"macro-names" Syntax node.span
         (Printf.sprintf "`%s` is the macro's own name, which no other code can use" name)
      |> Diagnostic.note
           "a macro gives the file only a name it is handed, as in: (macro start [name] \
            `(let ~name 0))")
  in
  Option.iter refused (List.find_opt owned given);
  let own = ref Env.empty and marks = ref [] in
  let as_own name q (mark : Reader.mark) =
    if not (List.mem mark !marks) then marks := !marks @ [ mark ];
    let n = 1 + Option.get (List.find_index (( = ) mark) !marks) in
    let mine = Reader.own_name name n in
    own := Env.add mine (q, mark.module_) !own;
    mine
  in
  (* A dotted name's part before the dots is the name. *)
  let rename ~typed (n : Reader.node) f =
    match n.form with
    | Symbol s -> (
        match if typed then None else Analyze.dotted n.span s with
        | Some (owner, path) ->
            { n with form = Symbol (String.concat "." (f owner :: path)) }
        | None -> { n with form = Symbol (f s) })
    | _ -> n
  in
  let written ~typed (n : Reader.node) =
    match n.mark with
    | None -> n
    | Some mark ->
        rename ~typed n (fun name ->
            let q = meant st mark.module_ name in
            let is_global =
              Analyze.is_upper name
              || name.[0] = '^'
              || (name <> "/" && String.contains name '/')
            in
            if List.mem name (Analyze.special_forms @ [ "_"; "&"; "|"; "::" ]) then name
            else if if is_global then resolve st name = q else typed then name
            else as_own name q mark)
  in
  let node = Expand.names ~here written node in
  (* A local by the name of a global that a macro uses would hide it. *)
  let used = Env.fold (fun _ (q, _) used -> q :: used) !own [] in
  let handed ~typed (n : Reader.node) =
    if typed || n.mark <> None || List.memq n given then n
    else
      rename ~typed n (fun name ->
          if List.mem name used then
            as_own name (resolve st name) { module_ = here; use = 0 }
          else name)
  in
  let node = if used = [] then node else Expand.names ~here handed node in
  ({ st with own = !own }, node)

(* A name that a ` of a macro, or of a function for one, uses must be known here, so that
   this is refused and not each use of it. *)
let known_names st node =
  let given, used, around = Expand.written ~is_upper:Analyze.is_upper node in
  let given = List.map Reader.to_source (given_names node) @ given in
  let known name =
    List.mem name (Analyze.special_forms @ given)
    || defined st (resolve st name)
    (* A macro of the file, maybe further down. *)
    || Env.mem (qualify st name) st.hands
  in
  let check (n : Reader.node) =
    let name = Reader.to_source n in
    let name = Option.fold ~none:name ~some:fst (Analyze.dotted n.span name) in
    if known name then ()
    else if List.mem name around then
      Diagnostic.fail
        (Diagnostic.make ~why:"quasiquote" Name n.span
           (Printf.sprintf "in a `, what the macro calls `%s` is `~%s`" name name)
        |> Diagnostic.fix (Edit (n.span, Diagnostic.rename name ("~" ^ name))))
    else if Analyze.is_upper name then Infer.unknown_constructor st.env name n.span
    else Infer.unknown_name st.env name n.span given
  in
  match node.form with
  | List ({ form = Symbol ("macro" | "fn"); _ } :: _) -> List.iter check used
  | _ -> ()

(* What Lift asks of the names in [top]. A value the program defines may change, if only
   by a line typed at the prompt later. *)
let known st top =
  let used = refers top in
  let user n = match Env.find_opt n st.defs with Some d -> d.user | None -> false in
  let type_ n =
    if List.mem n used then
      Option.map (fun (t : Types.scheme) -> t.ty) (Env.find_opt n st.env.vars)
    else None
  in
  let changes n =
    Env.mem n st.env.changing
    ||
    match type_ n with
    | Some (Fun _) -> false
    | Some _ -> user n
    | None -> List.mem n st.ahead
  in
  let calls n =
    match type_ n with
    | Some (Fun (params, _, acts)) when acts <> Types.acts ->
        let may = function Types.Fun (_, _, a) -> a <> Types.plain | _ -> false in
        let which = List.map may params in
        if acts = Types.plain || List.mem true which then Some which else None
    | _ -> None
  in
  { Lift.changes; calls; makes = (fun n -> Env.mem n st.env.ctors) }

(* A top-level form, expanded, analyzed and with its names resolved. *)
let analyze s st node =
  let macro (head : Reader.node) =
    let name = Reader.to_source head in
    let q =
      match head.mark with
      | Some { module_; _ } -> meant st module_ name
      | None -> resolve st name
    in
    Option.map (fun m -> call_macro s m (short st q)) (Env.find_opt q st.macros)
  in
  let st, node = own_names st (Expand.expand ~macro node) in
  (Analyze.is_macro := fun n -> Env.mem (resolve st n) st.macros);
  (Analyze.is_type := fun n -> Env.mem (resolve st n) st.env.types);
  (Analyze.is_value := fun n -> Env.mem (resolve st n) st.env.ctors);
  Analyze.is_given := gives s st;
  let top = Analyze.analyze_top ~trusted:s.trusted node in
  if not s.trusted then known_names st node;
  own_changes s st top;
  let top = resolve_top st top in
  Lift.top (known st top) top

(* Where a user module's file is: a.b-c is a/b-c.vas, next to the program. *)
let path s module_ =
  let file = String.map (fun c -> if c = '.' then '/' else c) module_ ^ ".vas" in
  if s.base_dir = "." then file else Filename.concat s.base_dir file

(* Reads it, or fails with Sys_error. vastra serve notes what a check read. *)
let read = ref (fun path -> In_channel.with_open_bin path In_channel.input_all)

(* In a page or a program nothing shows a top-level expression's value: one
   other than Unit would be dropped, and may hold a failure. *)
let dropped s st (scheme : Types.scheme) (span : Reader.span) ~runs =
  let fail message note =
    Diagnostic.fail
      (Diagnostic.make ~why:"body-lines" Type span message |> Diagnostic.note note)
  in
  match scheme.ty with
  | Con ("Unit", []) | Var _ | Gen _ -> ()
  | _ when s.file = None || not s.run_tasks -> ()
  | t when runs && not (Types.holds_result t) -> ()
  | _ when runs ->
      fail
        (Printf.sprintf
           "this line gives %s, which may hold a failure, and nothing takes it"
           (show st scheme))
        "take it with match or with, or drop it on purpose with (let _ ...)"
  | _ ->
      fail
        (Printf.sprintf "this line gives %s, which nothing takes" (show st scheme))
        "a line that only computes does nothing here: name its value with let, or run a \
         task with @"

(* A definition as written: checking it fills in what a type supplies, which a
   type defined again may no longer do, and drops the other platform's code, so its
   next check starts from here. *)
let as_new (top : Ast.top) =
  match top with
  | Def d -> Ast.Def { d with value = Ast.rename Fun.id ~unseen:true d.value }
  | top -> top

let exprs = function
  | Ast.Def { value = e; _ } | Expr e | On { handler = e; _ } | Macro { body = e; _ } ->
      [ e ]
  | View v -> [ v.place; v.draw ]
  | Type _ | Native _ | Ns _ -> []

(* A form that ran, kept for Compile. *)
let traced s entry =
  if not s.aside then s.trace <- Option.map (fun t -> entry :: t) s.trace

(* Whether code is only checked: all of it, or the other platform's. *)
let only_checked s = s.check_only || s.aside

(* Evaluates a line with [f], now or once all of the program is checked. *)
let evaluate s ?(name = "") f =
  let file = s.file and source = s.source in
  let there () =
    let was_file = s.file and was_source = s.source in
    s.file <- file;
    s.source <- source;
    Fun.protect f ~finally:(fun () ->
        s.file <- was_file;
        s.source <- was_source)
  in
  if not s.aside then
    if s.check_only || s.checks_first then s.waiting <- (name, there) :: s.waiting
    else f ()

(* A macro runs while the program is checked, so what it reads is evaluated by then,
   unless only running the program gives it. *)
let evaluate_for s st (name : Ast.binding) body =
  let seen = Hashtbl.create 16 in
  let unknown read n =
    let span = Option.value (use_of read body) ~default:name.name_span in
    Diagnostic.fail
      (Diagnostic.make ~why:"quasiquote" Name span
         (Printf.sprintf "`%s` is known only when the program runs" (short st n))
      |> Diagnostic.note
           (Printf.sprintf "the macro `%s` runs before, while the program is checked"
              (short st name.name)))
  in
  let rec go read n =
    if not (Hashtbl.mem seen n) then (
      Hashtbl.add seen n ();
      match (Env.find_opt n st.defs, List.assoc_opt n s.waiting) with
      | Some { top = Def { value = { kind = Run _; _ }; _ }; _ }, Some _ ->
          unknown read n
      | _, Some _ when Env.mem n st.env.changing -> unknown read n
      | Some { deps; _ }, waits ->
          List.iter (go read) deps;
          s.waiting <- List.remove_assoc n s.waiting;
          Option.iter (fun f -> f ()) waits
      | None, _ -> ())
  in
  if s.waiting <> [] then List.iter (fun n -> go n n) (Ast.references body)

(* The platforms the module in [source] runs on. *)
let runs_on source =
  match Reader.read_all source with
  | Ok (first :: _) -> (
      match Analyze.analyze_top ~trusted:true first with
      | Ns { targets = _ :: _ as targets; _ } -> targets
      | _ | (exception Diagnostic.Error _) -> Infer.platforms)
  | _ -> Infer.platforms

(* The platforms that have a global. *)
let found_on st name =
  let module_ =
    match String.index_opt name '/' with
    | Some i -> String.sub name 0 (i + 1)
    | None -> name
  in
  match (Env.find_opt name st.only, Env.find_opt module_ st.only) with
  | Some on, _ | None, Some on -> on
  | None, None -> Infer.platforms

(* A name that one platform has is used only by code that runs just there: the clause
   of a platform, a module that says its target, or what is typed at a prompt. *)
let own_platform s st top =
  let here = if s.file = None then [ s.platform ] else st.env.scope.runs_on in
  let runs (u : Ast.use) = Option.fold u.clause ~none:here ~some:(fun p -> [ p ]) in
  let away (u : Ast.use) =
    let on = found_on st u.used in
    not (List.for_all (fun p -> List.mem p on) (runs u))
  in
  let place (u : Ast.use) = (u.at.start, u.at.stop, u.used) in
  let first a b = compare (place a) (place b) in
  match List.sort first (List.filter away (uses top)) with
  | [] -> ()
  | u :: _ ->
      let on = List.hd (found_on st u.used) and shared = List.length (runs u) > 1 in
      let line =
        Printf.sprintf "this line runs %s%s"
          (if on = "js" then "natively" else "in JavaScript")
          (if shared then " too" else "")
      in
      let name =
        match u.by with
        | Some m when found_on st (resolve st m) <> Infer.platforms -> m
        | _ -> u.used
      in
      let rec dotted (e : Ast.expr) =
        match e.kind with
        | Call { func; args = { kind = Var owner; _ } :: path :: _ }
          when func.origin = Some "." && func.span = u.at ->
            Some (Infer.by_keys func (short st owner) path)
        | _ -> List.find_map dotted (Ast.children e)
      in
      (match if u.by = Some "." then List.find_map dotted (exprs top) else None with
      | Some by_keys ->
          Diagnostic.make ~why:"javascript" Name u.at
            ("a dot reaches into JavaScript, and " ^ line)
          |> by_keys
      | None ->
          Diagnostic.make ~why:"platform" Name u.at
            (Printf.sprintf "`%s` is only %s, and %s" (short st name)
               (if on = "js" then "in JavaScript" else "native")
               line))
      |> Diagnostic.note
           (if shared then
              Printf.sprintf
                "put it in a platform's :%s clause, or say (:target :%s) in the ns" on on
            else Printf.sprintf "it goes in a platform's :%s clause" on)
      |> Diagnostic.fail

(* A top-level form, analyzed, run: [text] is its source. *)
let rec run_analyzed s st text (node : Reader.node) (top : Ast.top) =
  let shown = (not s.trusted) && s.loading = [] in
  (match top with
  | Expr _ when shown && not s.aside ->
      s.expressions <- s.expressions @ [ (Option.map fst s.file, text) ]
  | _ -> ());
  let st', outcome = run_top s st text node top in
  (match top with Native _ | Macro _ -> note_copies s st' top | _ -> ());
  let top = match top with On o -> Ast.On { o with window = s.window } | top -> top in
  traced s (ran s st st' top, outcome, shown);
  (st', outcome)

(* A dotted name reaches into JavaScript through vastra.js, which a file that writes
   one need not require. *)
and reaching s st top =
  match List.find_opt (fun (u : Ast.use) -> u.by = Some ".") (uses top) with
  | None -> st
  | Some { at; _ } ->
      let scope = st.env.scope in
      let everywhere = with_scope st { scope with runs_on = Infer.platforms } in
      let js = { Ast.module_ = "vastra.js"; alias = None; refer = []; at } in
      with_scope (require s everywhere js) scope

and run_top s st text node top =
  match top with
  | Type _ -> (
      match run_types s st [ (text, node, top) ] with
      | st, [ outcome ] -> (st, outcome)
      | _ -> assert false)
  | Native { name; ty; later; ocaml } ->
      let st =
        if ocaml = None then st
        else { st with only = Env.add name.name [ "native" ] st.only }
      in
      let scheme = Infer.native_scheme ~later st.env ty in
      let value =
        match (ocaml, List.assoc_opt name.name (Builtins.all @ !Builtins.extra)) with
        | Some _, _ when Ocaml_calls.signature ty = None ->
            Diagnostic.fail
              (Diagnostic.make Type name.name_span
                 "an OCaml value takes and gives Float, Int, String, Bool, Unit, \
                  or vectors of them")
        | Some _, _ when only_checked s -> Value.Unit
        | Some (path, packages), _ -> !Ocaml_calls.load ~name:name ~path ~packages ty
        | None, Some v -> v
        (* Checking for `vastra build`: the target provides the implementation. *)
        | None, None when only_checked s -> Value.Unit
        | None, None ->
            Diagnostic.fail
              (Diagnostic.make ~why:"bug" Name name.name_span
                 ("no native implementation for " ^ name.name))
      in
      ( set_value s st name.name scheme value,
        Defined
          {
            name = short st name.name;
            ty = show st ?width:s.width ~col:2 scheme;
          } )
  | Def { name; value; _ } ->
      once s st name;
      (match value.kind with
      | Run _ when not (s.run_tasks || s.aside) ->
          Diagnostic.fail
            (Diagnostic.make ~why:"vastra-file" Command value.span
               (Printf.sprintf
                  "`%s` runs a task to get its value, and `vastra FILE` runs no tasks"
                  (short st name.name))
            |> Diagnostic.note "`vastra run` runs tasks, as does the REPL"
            |> fun d ->
            Option.fold s.file ~none:d ~some:(fun (path, _) ->
                Diagnostic.fix (Run ("vastra run " ^ path)) d))
      | _ -> ());
      (* A function used above it had a stand-in type, not an old one. *)
      let ahead = List.mem name.name st.env.waiting in
      let source = as_new top in
      let deps = List.filter (( <> ) name.name) (Ast.references value) in
      let scheme, st = checked s st top text node.span in
      let previous =
        match Env.find_opt name.name st.env.vars with
        | Some _ when ahead -> None
        | Some p -> Some p
        | None ->
            Option.map
              (fun x -> x.old)
              (List.find_opt (fun (x : suspension) -> x.name = name.name) st.suspended)
      in
      let changed =
        match previous with
        | Some p -> not (Infer.same st.env p scheme)
        | None -> false
      in
      (* The running program's data keeps a shape its file describes. *)
      if changed && Env.mem name.name st.env.changing then
        owned s st "the type of" name.name name.name_span [];
      (* A build runs a native wherever its name is, so a native the program
         defines again is told from it. *)
      let native =
        Env.mem (key st name.name) st.values && not (Env.mem name.name st.defs)
      in
      let after = if changed || native then new_version st name.name else st in
      let fn = match value.kind with Fn _ -> true | _ -> false in
      let skip = (not fn) && (only_checked s || s.checks_first) in
      (* Saving a file restarts the lines that changed, and the values computed
         from one that restarts, through the functions they call too. A value
         on a line that didn't keeps what it holds, what set! gave included;
         a name the file's code changes is the program's state, so it keeps
         what fits even when what it reads restarts. *)
      let seen = Hashtbl.create 16 in
      let rec stale n =
        List.mem n s.fresh
        || (not (Hashtbl.mem seen n))
           && (Hashtbl.add seen n ();
               match Env.find_opt n st.defs with
               | Some { top = Def { value = { kind = Fn _; _ }; _ }; deps; _ } ->
                   List.exists stale deps
               | _ -> false)
      in
      let same_text =
        match (s.file, Env.find_opt name.name st.defs) with
        | Some (file, _), Some { text = t; at = Some (f, _); _ } -> t = text && f = file
        | _ -> false
      in
      let same_line =
        same_text && (not fn)
        && (Env.mem name.name st.env.changing || not (List.exists stale deps))
      in
      let kept =
        if same_line && Option.is_some previous && not changed then
          Env.find_opt (key st name.name) st.values
        else None
      in
      (* A function on a line that didn't change is the same, and so is a value
         made again only for its new type. *)
      if not (s.aside || same_line || (fn && same_text)) then
        s.fresh <- name.name :: s.fresh;
      (match (kept, value.kind, s.file) with
      | None, (Fn _), _ | _, _, None -> ()
      | None, _, Some _ when Option.is_some previous && not s.aside ->
          s.restarted <- s.restarted @ [ short st name.name ]
      | _ -> ());
      let v =
        match kept with
        | Some cell -> !cell
        | None when skip -> Value.Unit
        | None -> (
            let v =
              Eval.eval_def (evaluator s node.span) name.name (running st after value)
            in
            (* A name the file changes, on a line that didn't change, whose type
               did: it keeps what fits. *)
            match (previous, Env.find_opt (key st name.name) st.values) with
            | Some p, Some { contents = old }
              when same_line && changed && Env.mem name.name st.env.changing ->
                let v, reset = keep st.env old p.ty scheme.ty v in
                s.notes <- s.notes @ reset_note (short st name.name) reset;
                v
            | _ -> v)
      in
      let st =
        remember s (set_value s after name.name scheme v) name.name source text deps
          node.span
      in
      (if skip then
         let cell = Env.find (key st name.name) st.values in
         evaluate s ~name:name.name (fun () ->
             let value = running st after value in
             cell := Eval.eval_def (evaluator s node.span) name.name value));
      if changed then s.changed <- s.changed @ [ short st name.name ];
      let st = if changed then suspend st name.name node.span else st in
      ( st,
        Defined
          {
            name = short st name.name;
            ty = show st ?width:s.width ~col:2 scheme;
          } )
  | Macro { name; params; rest; body; _ } ->
      once s st name;
      Infer.check_macro st.env params rest body;
      evaluate_for s st name body;
      let all = params @ Option.to_list rest in
      let bound = List.map (fun (b : Ast.binding) -> b.name) all in
      let body = Ast.rename (key st) ~bound body in
      let lambda = { Ast.params = all; gives = None; body } in
      let run =
        Value.Closure
          { name = None; lambda; locals = []; globals = s.globals; source = !Eval.source }
      in
      let module_ = st.env.scope.module_ in
      let m = { run; params = List.length params; rest = rest <> None; module_ } in
      let st = { st with macros = Env.add name.name m st.macros } in
      ( remember s st name.name top text (Ast.references body) node.span,
        Declared ("macro " ^ short st name.name) )
  | Ns { name; requires; targets; imports } ->
      if targets <> [] && not (List.mem s.platform targets || s.aside) then
        Diagnostic.fail
          (Diagnostic.make ~why:"modules" Name node.span
             (Printf.sprintf "the module %s runs only on %s, not on %s" name
                (String.concat ", " targets) s.platform));
      let runs_on = if targets = [] then Infer.platforms else targets in
      let scope = { Infer.module_ = Some name; runs_on; aliases = []; refers = [] } in
      let st = with_scope st scope in
      let st = List.fold_left (require s) st requires in
      (List.fold_left (import s) st imports, Declared ("module " ^ name))
  (* A handler and a view: made now, and given to the runtime when the
     submission is accepted. *)
  | On o ->
      let scheme, st = checked s st top text node.span in
      s.window <-
        (match scheme.ty with
        | Fun ([ Con (e, []) ], _, _) -> e = Infer.type_key st.env "vastra.window/Event"
        | _ -> false);
      let window = s.window in
      evaluate s (fun () ->
          let handler = Ast.rename (key st) o.handler in
          let handle = Eval.eval (evaluator s node.span) handler [] in
          let from = Option.map fst s.file in
          s.handlers <- s.handlers @ [ { Value.from; window; handle } ]);
      if not s.window then s.ons <- s.ons @ [ (o.handler, node.span) ];
      (st, Declared ("on " ^ o.shown))
  | View v ->
      let known = st.env.messages <> None in
      let _, st = checked s st top text node.span in
      if s.loading = [] && (not known) && st.env.messages <> None then
        s.sends <- Some node.span;
      evaluate s (fun () ->
          let eval e = Eval.eval (evaluator s node.span) (Ast.rename (key st) e) [] in
          let place = eval v.place and draw = eval v.draw in
          s.views <- s.views @ [ { Value.at = Option.map fst s.file; place; draw } ]);
      (st, Declared ("view " ^ v.shown))
  (* `vastra FILE` runs no tasks: the one an @ would run is shown. *)
  | Expr { kind = Run task; _ } when not s.run_tasks -> run_top s st text node (Expr task)
  | Expr e when only_checked s || s.checks_first || s.definitions_only ->
      let scheme, st = checked s st top text node.span in
      let e, runs = match e.kind with Run task -> (task, true) | _ -> (e, false) in
      dropped s st scheme node.span ~runs;
      if not s.definitions_only then
        evaluate s (fun () ->
            let ev = evaluator s node.span and e = Ast.rename (key st) e in
            if runs then ignore (Eval.run_line ev e []) else ignore (Eval.eval ev e []));
      if runs || Ast.acts e then s.acts <- true;
      if s.elsewhere && (not s.definitions_only) && s.loading = [] then
        s.results <- s.results @ [ (Value.Unit, scheme) ];
      ( st,
        Evaluated
          {
            value = "";
            ty = show st ?width:s.width ~col:2 scheme;
          } )
  | Expr e ->
      let scheme, st = checked s st top text node.span in
      let e, runs = match e.kind with Run task -> (task, true) | _ -> (e, false) in
      dropped s st scheme node.span ~runs;
      let ev = evaluator s node.span and e = Ast.rename (key st) e in
      match if runs then Eval.run_line ev e [] else Some (Eval.eval ev e []) with
      | None -> (st, Declared "task started")
      | Some v ->
          (* What the prompt gives back is kept as a copy: it may be the file's state,
             which changes in place. *)
          let v = Value.copied_all v in
          if s.loading = [] then s.results <- s.results @ [ (v, scheme) ];
          ( st,
            Evaluated
              {
                value = Value.to_string ~name:(short st) ?width:s.width v;
                ty = show st ?width:s.width ~col:2 scheme;
              } )

(* Types defined together: each may name the others, and itself. *)
and run_types s st members =
  let defs =
    List.map
      (function
        | _, _, Ast.Type { name; params; ctors; shape } -> (name, params, ctors, shape)
        | _ -> assert false)
      members
  in
  let changed = Infer.changes st.env defs in
  List.iter
    (fun ((name : Ast.binding), _, _, _) ->
      if changed then (
        owned s st "the type" name.name name.name_span [];
        (* In one submission a type has one definition, as in a built program. *)
        if List.mem name.name s.declared then
          Diagnostic.fail
            (Diagnostic.make ~why:"defined-once" Type name.name_span
               (Printf.sprintf "the type `%s` is already defined" (short st name.name))
            |> Diagnostic.note
                 "a type has one definition in a file, or in one submission at the \
                  prompt"));
      s.declared <- name.name :: s.declared)
    defs;
  let uses (name : Ast.binding) =
    match Env.find_opt (Infer.type_key st.env name.name) st.env.types with
    | Some def -> List.map fst def.ctors
    | None -> []
  in
  let old ((name : Ast.binding), _, _, _) = (name.name, uses name) in
  let olds = List.map old defs in
  let env = Infer.define_types st.env defs in
  let ctors = List.concat_map (fun (_, _, ctors, _) -> ctors) defs in
  List.iter
    (fun (c : Ast.ctor) -> Option.iter (Hashtbl.replace Value.words c.ctor_name) c.word)
    ctors;
  let values =
    List.fold_left
      (fun vs (c : Ast.ctor) ->
        let value = constructor_value c.ctor_name (List.length c.fields) in
        Env.add c.ctor_name (ref value) vs)
      st.values ctors
  in
  (* A match on types opens a named map that holds itself, under a name no
     program can write. *)
  let shape key (d : Infer.typedef) values =
    match d.shape with
    | Some t when d.holds_itself ->
        Env.add ("'" ^ key) (ref (Value.Told (Other (Infer.current env t)))) values
    | _ -> values
  in
  let values = Env.fold shape env.types values in
  s.globals := values;
  let one st ((text, (node : Reader.node), top), (name, params, _, shape)) =
    let name : Ast.binding = name in
    let params = List.map (fun (p : Ast.binding) -> p.name) params in
    let shown = String.concat " " (short st name.name :: params) in
    let deps = Option.fold shape ~none:[] ~some:Ast.type_names in
    let st = remember s st name.name top text deps node.span in
    if changed then s.changed <- s.changed @ [ short st name.name ];
    let uses = List.assoc name.name olds in
    ( (if changed then suspend ~uses st name.name name.name_span else st),
      Declared ("type " ^ if params = [] then shown else "(" ^ shown ^ ")") )
  in
  List.fold_left_map one { st with env; values } (List.combine members defs)

(* Runs a file's forms, or a submission's, and gives their outcomes. A
   function or a type is known everywhere in it, so one used above its
   definition runs first, and one that reads a let further down waits for
   it; values run in the order written. Of functions that use each other,
   the first to run sees the others' types as unknowns (Infer.ahead). *)
and run_nodes s st source nodes =
  let nodes = Array.of_list nodes in
  let module_ =
    match module_of (Array.to_list nodes) with
    | Some m -> Some m
    | None -> st.env.scope.module_
  in
  let q x = match module_ with Some m -> m ^ "/" ^ x | None -> x in
  let index = Hashtbl.create 16 in
  Array.iteri
    (fun i node ->
      List.iter (fun x -> Hashtbl.replace index (q x) (i, true)) (hoisted node);
      Option.iter (fun x -> Hashtbl.replace index (q x) (i, false)) (let_name node))
    nodes;
  let outer = st.ahead in
  let st = ref { st with ahead = Hashtbl.fold (fun x _ l -> x :: l) index [] } in
  let tops = Array.map (fun _ -> None) nodes in
  let outcomes = Array.map (fun _ -> None) nodes in
  let top i =
    match tops.(i) with
    | Some t -> t
    | None ->
        let t = analyze s !st nodes.(i) in
        st := reaching s !st t;
        own_platform s !st t;
        if List.exists Ast.splits (exprs t) then s.splits <- true;
        tops.(i) <- Some t;
        t
  in
  let finished i = Option.is_some outcomes.(i) in
  (* The names of this submission [i] uses that haven't run yet. *)
  let uses i =
    List.filter_map
      (fun x ->
        match Hashtbl.find_opt index x with
        | Some (j, hoist) when j <> i && not (finished j) -> Some (x, j, hoist)
        | _ -> None)
      (refers (top i))
  in
  (* The forms [root] needs, in an order they can run in, itself last, and a
     let among them that hasn't run: its name, its form, and the form that
     reads it. *)
  let needs root =
    let seen = Hashtbl.create 8 and order = ref [] and waits = ref None in
    let rec go i =
      if not (Hashtbl.mem seen i) then (
        Hashtbl.add seen i ();
        List.iter
          (fun (x, j, hoist) ->
            if hoist then go j else if !waits = None then waits := Some (x, j, i))
          (uses i);
        order := i :: !order)
    in
    go root;
    (List.rev !order, !waits)
  in
  let text i =
    let { Reader.start; stop } = nodes.(i).span in
    String.sub source start (stop - start)
  in
  (* The types not run yet that type [i] reaches, itself included: with [i]
     last in the order, they name each other. *)
  let group i =
    let seen = Hashtbl.create 4 in
    let rec go i =
      if not (Hashtbl.mem seen i) then (
        Hashtbl.add seen i ();
        List.iter (fun (_, j, _) -> match top j with Type _ -> go j | _ -> ()) (uses i))
    in
    go i;
    List.sort compare (Hashtbl.fold (fun i () l -> i :: l) seen [])
  in
  (* The outcomes are given in the order the forms ran, which is what a
     program built with --show prints. *)
  let ran = ref [] in
  let finish i outcome =
    outcomes.(i) <- Some outcome;
    ran := i :: !ran
  in
  let stood_in = ref [] in
  (* The functions [top] uses that aren't defined, with a type for its uses to fix. *)
  let ahead known env top =
    let one (env : Infer.env) x =
      match Option.map (fun (j, _) -> tops.(j)) (Hashtbl.find_opt index x) with
      | Some (Some (Ast.Def { value = { kind = Fn _; _ }; _ } as other))
        when other != top && not (Env.mem x env.vars) ->
          Infer.ahead ?known:(List.assoc_opt x known) env x
      | _ -> env
    in
    List.fold_left one env (refers top)
  in
  let run ~known i =
    if not (finished i) then
      match top i with
      | Type _ when List.length (group i) > 1 ->
          let members = group i in
          let next, done_ =
            run_types s !st (List.map (fun j -> (text j, nodes.(j), top j)) members)
          in
          st := next;
          List.iter2
            (fun j outcome ->
              finish j outcome;
              let shown = (not s.trusted) && s.loading = [] in
              traced s (top j, outcome, shown))
            members done_
      | _ ->
          let env = ahead known !st.env (top i) in
          if env != !st.env then stood_in := i :: !stood_in;
          st := { !st with env };
          let next, outcome = run_analyzed s !st (text i) nodes.(i) (top i) in
          st := next;
          (* Only now are the macros of the files it requires known. *)
          (match top i with
          | Ns { requires = _ :: _; _ } ->
              let file = Option.map fst s.file in
              st := changing !st file source (Array.to_list nodes)
          | _ -> ());
          finish i outcome
  in
  (* A value that needs a let below it, itself or through a function. *)
  let too_early i x j via =
    let subject =
      match top i with
      | Def { name; _ } -> "`" ^ short !st name.name ^ "`"
      | _ -> "this line"
    in
    let through =
      match top via with Def { name; _ } when via <> i -> name.name | _ -> x
    in
    let needed =
      if via = i then "`" ^ short !st x ^ "`"
      else Printf.sprintf "`%s`, which reads `%s`" (short !st through) (short !st x)
    in
    let span =
      List.find_map (use_of through) (exprs (top i))
      |> Option.value ~default:nodes.(i).span
    in
    Diagnostic.fail
      (Diagnostic.make ~why:"order" Name span
         (Printf.sprintf "%s needs %s, defined on line %d, after it" subject needed
            (Diagnostic.line source nodes.(j).span.start))
      |> Diagnostic.note "a let is known from its line on")
  in
  let waiting = ref [] in
  let rec run_all ?known = function
    | [] -> ()
    | i :: _ as order when known = None && ahead [] !st.env (top i) != !st.env ->
        let env = !st.env and platform = s.platform in
        run_all order
          ~known:(Infer.errors_ahead ~platform ~ahead env (List.map top order))
    | i :: rest ->
        run ~known:(Option.value known ~default:[]) i;
        run_all ?known rest
  in
  let attempt i =
    match needs i with
    | order, None -> run_all order
    | _, Some (_, j, _) when hoisted nodes.(i) <> [] -> waiting := (j, i) :: !waiting
    | _, Some (x, j, via) -> too_early i x j via
  in
  Array.iteri
    (fun i _ ->
      if not (finished i || List.exists (fun (_, h) -> h = i) !waiting) then attempt i;
      (* What waited for a let that has run may run now. *)
      let ready, rest = List.partition (fun (j, _) -> finished j) !waiting in
      waiting := rest;
      List.iter (fun (_, h) -> attempt h) (List.rev ready))
    nodes;
  (* A type shown while another's was a stand-in is shown as it ended, by
     the program built too. *)
  List.iter
    (fun i ->
      match top i with
      | Def { name; _ } ->
          let ty = show !st ?width:s.width ~col:2 (Env.find name.name !st.env.vars) in
          let outcome = Defined { name = short !st name.name; ty } in
          outcomes.(i) <- Some outcome;
          let ended = function
            | (Ast.Def d as top), _, shown when d.name.name = key !st name.name ->
                (top, outcome, shown)
            | entry -> entry
          in
          s.trace <- Option.map (List.map ended) s.trace
      | _ -> ())
    !stood_in;
  let env = !st.env in
  List.iter (fun check -> check env) (List.rev env.undecided);
  let st = { !st with ahead = outer; env = { env with undecided = [] } } in
  (st, List.rev_map (fun i -> Option.get outcomes.(i)) !ran)

(* An ES module, or what the platform has, named in this module as a js/Value. *)
and import s st (i : Ast.import) =
  if not (List.mem "js" st.env.scope.runs_on) then
    Diagnostic.fail
      (Diagnostic.make ~why:"modules" Name i.import_at
         "JavaScript is imported only where it runs"
      |> Diagnostic.note "a module that imports one says (:target :js)");
  let js = { Ast.module_ = "vastra.js"; alias = None; refer = []; at = i.import_at } in
  let st = require s st js in
  (* JavaScript's platform is only checked, for printing: the printed program
     loads the module when it starts. *)
  let value = Value.Unit in
  let span = i.import_at in
  let ty = Reader.node (Symbol "vastra.js/Value") span in
  let name = qualify st i.local in
  let st = { st with only = Env.add name [ "js" ] st.only } in
  set_value s st name (Infer.native_scheme st.env ty) value

(* Brings a module into scope, loading it first if needed. *)
and require s st (r : Ast.require) =
  (* Files that require each other can't load: each runs its lets when it
     loads, so none could load first. *)
  if List.mem r.module_ s.loading then (
    let rec from = function m :: rest when m <> r.module_ -> from rest | loop -> loop in
    let loop = from (List.rev s.loading) in
    Diagnostic.fail
      (Diagnostic.make ~why:"modules" Name r.at
         (r.module_ ^ " requires "
         ^ String.concat ", which requires " (List.tl loop @ [ r.module_ ]))
      |> Diagnostic.note
           (if List.length loop = 2 then
              "move what both need into a third file that both require"
            else "move what they share into another file that they all require")));
  let st =
    if List.mem r.module_ st.loaded then (
      meets st r (found_on st (r.module_ ^ "/"));
      st)
    else load s st r
  in
  let refer n =
    let q = r.module_ ^ "/" ^ n in
    if not (defined st q) then
      Diagnostic.fail
        (Diagnostic.make ~why:"modules" Name r.at
           (Printf.sprintf "the module %s has no `%s`" r.module_ n));
    (n, q)
  in
  let aliases =
    match r.alias with
    | Some a -> (a, r.module_) :: st.env.scope.aliases
    | None -> st.env.scope.aliases
  in
  with_scope st
    { st.env.scope with aliases; refers = List.map refer r.refer @ st.env.scope.refers }

(* A module that never runs where the one requiring it does is refused. *)
and meets st (r : Ast.require) on =
  let here = st.env.scope.runs_on in
  if not (List.exists (fun p -> List.mem p on) here) then
    let on = String.concat ", " on and here = String.concat ", " here in
    Diagnostic.fail
      (Diagnostic.make ~why:"modules" Name r.at
         (Printf.sprintf "the module %s runs only on %s, not on %s" r.module_ on here))

(* A module comes from the standard library, or from a file under the
   program's directory: the module a.b-c is a/b-c.vas. *)
and load s st (r : Ast.require) =
  let path = path s r.module_ in
  let source, origin =
    match Stdlib_sources.find r.module_ with
    | Some source -> (source, r.module_)
    | None -> (
        match !read path with
        | source -> (source, path)
        | exception Sys_error _ ->
            Diagnostic.fail
              (Diagnostic.make ~why:"modules" Name r.at
                 ("cannot find the module " ^ r.module_)
              |> Diagnostic.note ("looked in the standard library and for " ^ path)))
  in
  let outer = st.env.scope in
  let in_file (d : Diagnostic.t) =
    if d.file = None then { d with file = Some (origin, source) } else d
  in
  let runs_on = runs_on source in
  meets st r runs_on;
  let st =
    {
      (with_scope st
         { module_ = Some r.module_; runs_on; aliases = []; refers = [] })
      with
      loaded = r.module_ :: st.loaded;
      only =
        (if List.length runs_on = 1 then Env.add (r.module_ ^ "/") runs_on st.only
         else st.only);
    }
  in
  let was_trusted = s.trusted and was_file = s.file and was_source = s.source in
  let was_aside = s.aside in
  s.aside <- not (List.mem s.platform runs_on);
  s.trusted <- Option.is_some (Stdlib_sources.find r.module_);
  s.loading <- r.module_ :: s.loading;
  s.file <- Some (origin, source);
  s.source <- source;
  (* A file may have no ns: its forms are those after this one. *)
  let ns = Ast.Ns { name = r.module_; requires = []; targets = []; imports = [] } in
  traced s (ns, Declared "", false);
  let st =
    try
      match Reader.read_all source with
      | Error e -> raise (Diagnostic.Error (Diagnostic.of_read_error e))
      | Ok nodes ->
          let st = changing st (Some origin) source nodes in
          fst (run_nodes s st source nodes)
    with Diagnostic.Error d ->
      s.trusted <- was_trusted;
      s.aside <- was_aside;
      s.loading <- List.tl s.loading;
      s.file <- was_file;
      s.source <- was_source;
      raise (Diagnostic.Error (in_file d))
  in
  s.trusted <- was_trusted;
  s.aside <- was_aside;
  s.loading <- List.tl s.loading;
  s.file <- was_file;
  s.source <- was_source;
  if st.env.scope.module_ <> Some r.module_ then
    Diagnostic.fail
      (Diagnostic.make ~why:"modules" Name r.at
         (Printf.sprintf "%s declares itself as %s" origin
            (Option.value st.env.scope.module_ ~default:"no module")));
  with_scope st outer

(* A type's constructors, if [name] is a type. *)
let constructors st name =
  match (Env.find name st.defs).top with
  | Type _ -> (
      match Env.find_opt (Infer.type_key st.env name) st.env.types with
      | Some t -> List.map fst t.ctors
      | None -> [])
  | _ -> []

(* Takes a name out of the session: new code no longer reaches it. Its cell
   stays for code already running, under a version nothing reuses. *)
let drop st name =
  let ctors = constructors st name and env = st.env in
  let types =
    match (Env.find name st.defs).top with
    | Type _ -> Env.remove (Infer.type_key env name) env.types
    | _ -> env.types
  in
  let st = new_version st name in
  {
    st with
    defs = Env.remove name st.defs;
    order = List.filter (( <> ) name) st.order;
    macros = Env.remove name st.macros;
    suspended = List.filter (fun (x : suspension) -> x.name <> name) st.suspended;
    env =
      {
        env with
        vars = Env.remove name env.vars;
        suspended = Env.remove name env.suspended;
        types;
        ctors = List.fold_left (fun m c -> Env.remove c m) env.ctors ctors;
      };
  }

(* The error of a submission whose redefinitions break the functions [broken],
   each with its reason. *)
let breaking st (broken : (suspension * Diagnostic.t) list) =
  let quoted name = Printf.sprintf "`%s`" (short st name) in
  let find name = List.find_opt (fun ((x : suspension), _) -> x.name = name) broken in
  let broken = List.filter_map find st.order in
  let causes =
    List.sort_uniq compare (List.map (fun (x, _) -> (x.cause_span, x.cause)) broken)
  in
  let breaks (_, cause) =
    let its = List.filter (fun (x, _) -> x.cause = cause) broken in
    Printf.sprintf "redefining %s breaks %s" (quoted cause)
      (Util.listed (List.map (fun (x, _) -> quoted x.name) its))
  in
  let mark d (span, _) = Diagnostic.mark span "" d in
  let reason d (x, (e : Diagnostic.t)) =
    Diagnostic.note (Printf.sprintf "in %s: %s" (quoted x.name) e.message) d
  in
  let which, all =
    match broken with [ (x, _) ] -> (quoted x.name, "both") | _ -> ("them", "them all")
  in
  let d =
    Diagnostic.make ~why:"redefinition" Type
      (fst (List.hd causes))
      (String.concat ", and " (List.map breaks causes))
  in
  List.fold_left reason (List.fold_left mark d (List.tl causes)) broken
  |> Diagnostic.note
       (Printf.sprintf "redefine %s in the same submission to change %s" which all)

(* Restore the suspended definitions that still check. One that checks with a
   new type takes it, in a new version, and its own dependents, already
   suspended, are checked against it. *)
let rec restore s st =
  let check st (x : suspension) =
    let def = Env.find x.name st.defs in
    let top = as_new def.top in
    try
      let use = use st top def.text def.at in
      let scheme, env = Infer.check_expr ~platform:s.platform ~use st.env top in
      (x, Ok (scheme, env, top))
    with Diagnostic.Error d -> (x, Error d)
  in
  let attempts = List.map (check st) st.suspended in
  match List.find_map (function x, Ok r -> Some (x, r) | _ -> None) attempts with
  | Some (x, (scheme, env, top)) ->
      let st = { st with env } in
      let changed = not (Infer.same env scheme x.old) in
      let st = if changed then new_version st x.name else st in
      if changed then s.changed <- s.changed @ [ short st x.name ];
      (* A function is made again, so it calls what the submission redefined;
         a value keeps what it was computed with. *)
      let value =
        match top with
        | Def ({ name; value = { kind = Fn _; _ } as e; _ } as d) ->
            s.aside <- not (List.mem s.platform (found_on st x.name));
            note_copies ~from:(Env.find x.name st.defs) s st top;
            let e = running st st e in
            let top =
              Ast.Def { d with name = { name with name = key st x.name }; value = e }
            in
            traced s (top, Declared "", false);
            s.aside <- false;
            Eval.eval_def (evaluator s x.cause_span) x.name e
        | _ -> !(Env.find (key st x.name) st.values)
      in
      restore s (set_value s st x.name scheme value)
  | None when st.suspended = [] -> st
  | None -> (
      (* What waits only for another may be fine, so each is checked again as if the
         others had kept their types. When all have, they still check together. *)
      let kept env (x : suspension) =
        let old = { x.old with ty = Infer.current env x.old.ty } in
        let suspended = Env.remove x.name env.Infer.suspended in
        { env with Infer.vars = Env.add x.name old env.vars; suspended }
      in
      let st_kept = { st with env = List.fold_left kept st.env st.suspended } in
      let again = List.map (check st_kept) st.suspended in
      let same = function
        | (x : suspension), Ok (scheme, env, _) -> Infer.same env scheme x.old
        | _ -> false
      in
      (* After a file changed, a function typed at the prompt that no longer
         checks is removed: an experiment never blocks the files. Its
         name starts a new version, so nothing reuses what running code has. *)
      let typed (x, _) = s.file <> None && (Env.find x.name st.defs).at = None in
      match List.partition typed attempts with
      | _ when List.for_all same again -> restore s st_kept
      | typed, [] ->
          let remove st ((x : suspension), result) =
            (match result with
            | Error (d : Diagnostic.t) ->
                s.notes <-
                  s.notes
                  @ [
                      Printf.sprintf
                        "note: removed `%s`, typed at the prompt, which no longer checks: %s"
                        (short st x.name) d.message;
                    ]
            | Ok _ -> ());
            drop st x.name
          in
          List.fold_left remove st typed
      | _, failed ->
          let errors =
            List.filter_map (function x, Error d -> Some (x, d) | _, Ok _ -> None)
          in
          let own = errors (List.filter (fun r -> not (typed r)) again) in
          Diagnostic.fail (breaking st (if own = [] then errors failed else own)))

(* After a file runs, the names it defined and no longer defines are dropped,
   and so is the code typed at the prompt that uses them, which the notes name:
   the file is the source of truth. *)
let forget s st file =
  let now = List.map fst s.defined @ s.declared in
  let stale =
    Env.fold
      (fun name (d : definition) names ->
        match d.at with
        | Some (f, _) when f = file && d.user && not (List.mem name now) -> name :: names
        | _ -> names)
      st.defs []
  in
  let rec go st = function
    | [] -> st
    | name :: rest when not (Env.mem name st.defs) -> go st rest
    | name :: rest ->
        let uses = name :: constructors st name in
        let uses_one (d : definition) = List.exists (fun u -> List.mem u d.deps) uses in
        let users =
          Env.fold
            (fun user (d : definition) users ->
              if d.at = None && uses_one d && not (List.mem user rest) then user :: users
              else users)
            st.defs []
        in
        List.iter
          (fun user ->
            s.notes <-
              s.notes
              @ [
                  Printf.sprintf
                    "note: removed `%s`, typed at the prompt, which used `%s`"
                    (short st user) (short st name);
                ])
          users;
        go (drop st name) (users @ rest)
  in
  go st stale

(* A file's handlers are one match: the first that matches takes the
   message, so an on that can never run is an error, and so is a message of
   the file's that none takes. One typed at the prompt comes after the file's.
   And a handler that leads, before it waits, to sending a message that comes
   back to it would never stop. *)
let one_match s st file =
  (* A file's handlers replace those it had; the prompt's add up. *)
  let replaced from = file <> None && from = file in
  let pattern (handler, _) = Option.get (Ast.handler_pattern handler) in
  let others =
    List.filter_map (fun (from, p) -> if replaced from then None else Some p) st.handled
  in
  let ours = List.map pattern s.ons in
  let signature = Infer.signature st.env in
  (match (file, List.rev s.ons) with
  | Some _, (_, last) :: _ -> Exhaustive.check ~clauses:`Handlers signature ours last
  | Some _, [] when others = [] ->
      Option.iter
        (fun span ->
          Diagnostic.fail
            (Diagnostic.make ~why:"messages" Type span
               "this view sends messages, and no handler takes them"
            |> Diagnostic.note "write what each message does: (on Add ...)"))
        s.sends
  | None, _ :: _ ->
      (* At the prompt, after the file's: only one that can never run is wrong. *)
      let rec each before = function
        | p :: rest ->
            let all = before @ [ p ] in
            (try Exhaustive.check ~clauses:`Handlers signature all p.Ast.pat_span
             with Diagnostic.Error d when d.message <> "this on can never run" -> ());
            each (before @ [ p ]) rest
        | [] -> ()
      in
      each others ours
  | _ -> ());
  (* Who takes a message, by its constructor: the first on whose pattern can. *)
  let ons = List.map (fun (h, span) -> (pattern (h, span), h, span)) s.ons in
  let taker c =
    List.find_index
      (fun ((p : Ast.pattern), _, _) ->
        match p.pat with PCtor (k, _) -> k = c | PWild | PVar _ -> true | _ -> false)
      ons
  in
  let sends e =
    let seen = Hashtbl.create 8 in
    let rec go e =
      List.concat_map
        (function
          | `Sends c -> [ c ]
          | `Calls f when not (Hashtbl.mem seen f) -> (
              Hashtbl.add seen f ();
              match Env.find_opt f st.defs with
              | Some { top = Def { value = { kind = Fn l; _ }; _ }; _ } -> go l.body
              | _ -> [])
          | `Calls _ -> [])
        (Ast.before_waiting e)
    in
    go e
  in
  let next i =
    let _, h, _ = List.nth ons i in
    List.filter_map
      (fun c -> Option.map (fun j -> (c, j)) (taker c))
      (Option.fold (Ast.handler_body h) ~none:[] ~some:sends)
  in
  let name i =
    match (let p, _, _ = List.nth ons i in p.pat) with
    | PCtor (c, _) -> "`" ^ short st c ^ "`'s handler"
    | _ -> "the handler that takes any message"
  in
  (* A path from [i] back to [start], as the messages sent along it. *)
  let rec back start seen i =
    List.find_map
      (fun (c, j) ->
        if j = start then Some [ c ]
        else if List.mem j seen then None
        else Option.map (fun path -> c :: path) (back start (j :: seen) j))
      (next i)
  in
  List.iteri
    (fun i (_, _, span) ->
      match back i [ i ] i with
      | Some (c :: rest) ->
          let whose c = Printf.sprintf ", whose handler sends `%s`" (short st c) in
          let text =
            String.concat ""
              (Printf.sprintf "%s sends `%s`" (name i) (short st c)
              :: List.map whose rest)
          in
          Diagnostic.fail
            (Diagnostic.make ~why:"messages" Type span (text ^ ", and would never stop")
            |> Diagnostic.note
                 "a handler that waits first, with an @, is a retry, and is fine")
      | _ -> ())
    ons;
  {
    st with
    handled =
      List.filter (fun (from, _) -> not (replaced from)) st.handled
      @ List.map (fun p -> (file, p)) ours;
  }

(* An error raised while code ran (a timer's, say), shown in the source of the
   code that raised it. *)
let render_running (d : Diagnostic.t) =
  match !Eval.source with
  | Some (origin, text) -> Diagnostic.render d text origin
  | None -> Diagnostic.render { d with span = Diagnostic.nowhere } "" ""

(* A runtime error in a function read from another file or submission is
   shown in that source. *)
let running_elsewhere s (d : Diagnostic.t) =
  match !Eval.source with
  | Some (_, text) as there when d.phase = Runtime && d.file = None && text != s.source ->
      { d with file = there }
  | _ -> d

(* The file's state, copied as a submission starts: what the submission
   writes in place, a failed one puts back as it was. *)
let saved_state st =
  Env.fold
    (fun q _ saved ->
      match Env.find_opt (key st q) st.values with
      | Some cell -> (cell, Value.copied_all !cell) :: saved
      | None -> saved)
    st.env.changing []

(* With [keep] false, everything is put back even when the submission
   succeeds: for checking. [fresh] is what the save defined anew in the files
   it took before this one. [aside]: the file is the other platform's. *)
let rec eval_source ?(keep = true) ?(fresh = []) ?(aside = false) ?file s source =
  Value.assigned := Some [];
  Eval.source := None;
  s.file <- Option.map (fun f -> (f, source)) file;
  s.source <- source;
  s.aside <- aside;
  let state = s.state and expressions = s.expressions in
  s.expressions <- [];
  s.changed <- [];
  s.declared <- [];
  s.defined <- [];
  s.handlers <- [];
  s.views <- [];
  s.ons <- [];
  s.sends <- None;
  s.restarted <- [];
  s.fresh <- fresh;
  s.notes <- [];
  s.results <- [];
  s.waiting <- [];
  let saved = ref [] in
  let attempt () =
    match Reader.read_all source with
    | Error e -> Error (Diagnostic.of_read_error e)
    | Ok nodes ->
        let st = changing s.state file source nodes in
        if not s.check_only then saved := saved_state st;
        (* A file sets its messages again: a save may change their type. *)
        let st =
          if file = None then st else { st with env = { st.env with messages = None } }
        in
        let st, outcomes = run_nodes s st source nodes in
        let st = restore s st in
        let st = Option.fold ~none:st ~some:(forget s st) file in
        s.state <- one_match s st file;
        if s.checks_first then List.iter (fun (_, f) -> f ()) (List.rev s.waiting);
        Ok outcomes
  in
  let result =
    try attempt () with
    | Diagnostic.Error d -> Error (running_elsewhere s d)
    | Stack_overflow -> Error (Diagnostic.too_deep Diagnostic.nowhere)
    | e -> Error (Diagnostic.bug Diagnostic.nowhere (Printexc.to_string e))
  in
  (* An atomic submission: a failed one puts back the cells it replaced, the
     file's state and the names it changed. *)
  let assigned = Option.value !Value.assigned ~default:[] in
  Value.assigned := None;
  if Result.is_error result || not keep then (
    List.iter (fun (cell, v) -> cell := v) assigned;
    List.iter (fun (cell, v) -> cell := v) !saved;
    List.iter (fun (cell, v) -> cell := v) s.undo;
    s.expressions <- expressions);
  if not keep then s.state <- state;
  s.undo <- [];
  s.globals := s.state.values;
  match result with
  | Ok outcomes ->
      if keep then (
        install s file;
        Value.handle_sent ();
        (* A window this opened runs its frames now. *)
        let loop = !Value.loop in
        Value.loop := ignore;
        loop ());
      Ok outcomes
  (* A file that fixes a name's type otherwise than before takes it over:
     it runs again, its definition leaving that part behind, which
     changes its type, so it keeps what fits. *)
  | Error { against = Some (name, u); _ }
    when file <> None && List.mem_assoc name s.defined && not (List.mem u s.disputed) ->
      s.disputed <- u :: s.disputed;
      let result = eval_source ~keep ~fresh ~aside ?file s source in
      s.disputed <- List.filter (( <> ) u) s.disputed;
      result
  | Error d -> Error d

(* What [source] would give, checked without running it, with nothing kept.
   Expressions give their types, with no value. *)
let check s source =
  let results = s.results and changed = s.changed and check_only = s.check_only in
  s.check_only <- true;
  let result = eval_source ~keep:false s source in
  (* A session that only checks, as serve's of a page, stays so. *)
  s.check_only <- check_only;
  s.results <- results;
  s.changed <- changed;
  result

let create ?(base_dir = ".") ?(trace = false) () =
  let empty =
    {
      env = Infer.empty_env;
      values = Env.empty;
      versions = Env.empty;
      defs = Env.empty;
      order = [];
      suspended = [];
      macros = Env.empty;
      loaded = [];
      only = Env.empty;
      changers = Env.empty;
      hands = Env.empty;
      handled = [];
      ahead = [];
      scopes = Env.empty;
      own = Env.empty;
    }
  in
  let s =
    {
      state = empty;
      globals = ref Env.empty;
      undo = [];
      trusted = true;
      run_tasks = false;
      base_dir;
      platform = "native";
      trace = None;
      check_only = false;
      checks_first = false;
      waiting = [];
      definitions_only = false;
      elsewhere = false;
      acts = false;
      expressions = [];
      file = None;
      source = "";
      changed = [];
      declared = [];
      defined = [];
      handlers = [];
      views = [];
      ons = [];
      sends = None;
      window = false;
      restarted = [];
      fresh = [];
      disputed = [];
      notes = [];
      why = None;
      results = [];
      loading = [];
      aside = false;
      splits = false;
      width = None;
      worked = Hashtbl.create 64;
      copies = [];
      noted = [];
      shares = [];
    }
  in
  if trace then s.trace <- Some [];
  match eval_source ~file:"prelude" s Prelude_source.source with
  | Ok _ ->
      s.trusted <- false;
      s
  | Error d ->
      failwith
        ("the prelude does not load:\n"
        ^ Diagnostic.render d Prelude_source.source "prelude")

(* The program in [path], checked before it is built for [platform]. One with a
   platform in it is then checked as the other runs it, since some refusals, as of a
   buffer's copy, wait until one clause is chosen. *)
let check_program ~platform ~run_tasks path source =
  let session platform =
    let s = create ~base_dir:(Filename.dirname path) ~trace:true () in
    s.platform <- platform;
    s.check_only <- true;
    s.run_tasks <- run_tasks;
    s
  in
  let s = session platform in
  match eval_source ~file:path s source with
  | Ok _ when s.splits ->
      let other = if platform = "js" then "native" else "js" in
      let aside = not (List.mem other s.state.env.scope.runs_on) in
      Result.map (fun _ -> s) (eval_source ~aside ~file:path (session other) source)
  | result -> Result.map (fun _ -> s) result

(* -- For the REPL ---------------------------------------------------------- *)

(* The type of an expression, without evaluating it. *)
let type_of_source s source =
  let whole = { Reader.start = 0; stop = String.length source } in
  try
    match Reader.read_all source with
    | Error e -> Error (Diagnostic.of_read_error e)
    | Ok [ node ] -> (
        match analyze s s.state node with
        | Expr _ as top ->
            Ok
              (show s.state ?width:s.width ~col:2
                 (fst
                    (Infer.check_expr ~general:true ~platform:s.platform ~use:""
                       s.state.env top)))
        | _ -> Error (Diagnostic.make ~why:"form" Syntax node.span
                        ":type takes an expression"))
    | Ok _ -> Error (Diagnostic.make ~why:"form" Syntax whole
                       ":type takes one expression")
  with Diagnostic.Error d -> Error d

(* A definition's type and documentation, by its name as typed here. *)
let doc s name =
  let q = resolve s.state name in
  Option.map
    (fun scheme ->
      let doc =
        match Env.find_opt q s.state.defs with
        | Some { top = Def { doc = Some d; _ }; _ } -> "\n  " ^ d
        | _ -> ""
      in
      name ^ " : " ^ show s.state scheme ^ doc)
    (Env.find_opt q s.state.env.vars)

(* Names as they would be typed here: the current module's own without its
   prefix, other modules' through their alias. *)
let names s =
  let st = s.state in
  let keys m = List.map fst (Env.bindings m) in
  let typed n =
    let aliased =
      List.filter_map
        (fun (alias, m) ->
          if String.starts_with ~prefix:(m ^ "/") n then
            Some
              (alias ^ String.sub n (String.length m) (String.length n - String.length m))
          else None)
        st.env.scope.aliases
    in
    (* Qualified names of other modules stay typable, besides their alias. *)
    let own = Option.map (fun m -> m ^ "/") st.env.scope.module_ in
    (if Option.fold own ~none:false ~some:(fun p -> String.starts_with ~prefix:p n) then
       short st n
     else n)
    :: aliased
  in
  List.concat_map typed (keys st.env.vars @ keys st.env.ctors @ keys st.macros)
  @ List.map fst st.env.scope.refers

(* A definition as :save writes it: as typed, except a copy of a moment of the
   session, one that read a name the code changes or took *1, *2 or *3.
   From a file its text would compute something else, so its value is written,
   when it can be written as code. *)
let source st name =
  let def = Env.find name st.defs in
  let moment d = Env.mem d st.env.changing || List.mem d [ "*1"; "*2"; "*3" ] in
  match def.top with
  | Def { value = { kind = Fn _; _ }; _ } -> def.text
  | Def { doc; _ } ->
      let v = !(Env.find (key st name) st.values) in
      if List.exists moment def.deps && Value.is_code v then
        let doc = match doc with Some d -> "\"" ^ Value.escape d ^ "\" " | None -> "" in
        let name = short st name in
        Printf.sprintf "(let %s %s%s)" name doc (Value.to_string ~name:(short st) v)
      else def.text
  | _ -> def.text

(* The user's definitions as source, types first, each after what it uses. *)
let export s =
  let user = List.filter (fun n -> (Env.find n s.state.defs).user) s.state.order in
  let is_type n =
    match (Env.find n s.state.defs).top with Type _ -> true | _ -> false
  in
  let types, values = List.partition is_type user in
  let rec sorted done_ = function
    | [] -> List.rev done_
    | pending ->
        let ready, rest =
          List.partition
            (fun n ->
              List.for_all
                (fun d -> List.mem d done_ || not (List.mem d pending))
                (Env.find n s.state.defs).deps)
            pending
        in
        if ready = [] then List.rev_append done_ pending
        else sorted (List.rev_append ready done_) rest
  in
  String.concat "\n\n" (List.map (source s.state) (types @ sorted [] values)) ^ "\n"

(* *1, *2, *3, defined as a definition would be: code that uses one keeps
   the version it was checked against if a later value has another type. *)
let define_result s name (value, scheme) =
  let st = s.state in
  let scheme = Infer.kept_as st.env scheme in
  let st =
    match Env.find_opt name st.env.vars with
    | Some p when not (Infer.same st.env p scheme) -> new_version st name
    | _ -> st
  in
  s.state <- set_value s st name scheme value;
  s.undo <- []

let push_result s result =
  let st = s.state in
  let previous n =
    Option.map
      (fun scheme -> (!(Env.find (key st n) st.values), scheme))
      (Env.find_opt n st.env.vars)
  in
  let one = previous "*1" and two = previous "*2" in
  Option.iter (define_result s "*3") two;
  Option.iter (define_result s "*2") one;
  define_result s "*1" result

(* :dir: the session's own definitions, or every name starting with a
   prefix, each with its type; a name the code changes also shows its live
   value. *)
let dir ?value s prefix =
  let st = s.state in
  let line (typed, q) =
    match Env.find_opt q st.env.vars with
    | Some scheme ->
        let value =
          match (value, Env.find_opt (key st q) st.values) with
          | Some f, _ when Env.mem q st.env.changing ->
              Option.fold (f typed) ~none:"" ~some:(( ^ ) "  = ")
          | None, Some { contents = v } when Env.mem q st.env.changing ->
              "  = " ^ Value.to_string ~name:(short st) v
          | _ -> ""
        in
        Some (typed ^ " : " ^ show st scheme ^ value)
    | None when Env.mem q st.macros -> Some (typed ^ " : a macro")
    | None when Env.mem q st.env.types -> Some (typed ^ " : a type")
    | None ->
        Option.map
          (fun t -> typed ^ " : a constructor of " ^ short st t)
          (Env.find_opt q st.env.ctors)
  in
  (* Each found by its own name, and written short unless that reaches another;
     with a prefix, as typed. *)
  let written q = if resolve st (short st q) = q then short st q else q in
  let names =
    if prefix = "" then
      List.map
        (fun q -> (written q, q))
        (List.filter (fun n -> (Env.find n st.defs).user) st.order)
    else
      List.map
        (fun t -> (t, resolve st t))
        (List.sort_uniq compare (List.filter (String.starts_with ~prefix) (names s)))
  in
  String.concat "\n" (List.filter_map line names)

(* The names :dir shows with their values, the session's own that the
   program's code changes, as :dir writes them. For a page that runs the
   program printed: the values are the page's, given to dir. *)
let changing s =
  let st = s.state in
  List.filter_map
    (fun q ->
      if (Env.find q st.defs).user && Env.mem q st.env.changing then
        Some (if resolve st (short st q) = q then short st q else q)
      else None)
    st.order

(* What a REPL request gives. Its terminal shows each part in its own
   way; piped input prints [text]. [Output] is what tasks printed, in a page. *)
type problem = {
  label : string; (* "type error", or "" when there is no place to show *)
  message : string;
  start : int; (* a span of the submitted source; empty if none *)
  stop : int;
  others : (int * int) list; (* the places underlined more quietly *)
  notes : string list;
  text : string; (* with the source line and carets *)
}

type part = Outcome of outcome | Problem of problem | Note of string | Output of string

let refused message =
  Problem
    { label = ""; message; start = 0; stop = 0; others = []; notes = []; text = message }

(* What the REPL asks for again by itself, watched or shown last, only reads. *)
let not_asked =
  refused
    "only an expression that changes nothing and runs no task can be watched: asking \
     again must do nothing else"

let problem source (d : Diagnostic.t) =
  let here = d.file = None && d.span.start >= 0 in
  Problem
    {
      label = Diagnostic.label d.phase;
      message = d.message;
      start = (if here then d.span.start else 0);
      stop = (if here then d.span.stop else 0);
      others = List.map (fun ((at : Reader.span), _) -> (at.start, at.stop)) d.marks;
      notes = d.notes @ Diagnostic.tried d source;
      text = Diagnostic.render ~on_screen:true d source "repl";
    }

let text = function
  | Outcome o -> outcome_to_string o
  | Problem p -> p.text
  | Note t | Output t -> t

(* A REPL request: the same whether the session is here or in a web page.
   A request may end with the width to lay what it shows out for: "eval 100". *)
let rec respond s request arg =
  (* A Ctrl+C is for what was running when it came. *)
  Atomic.set Eval.stop false;
  let request, width =
    match String.split_on_char ' ' request with
    | [ r; w ] -> (r, int_of_string_opt w)
    | _ -> (request, None)
  in
  s.width <- (if request = "eval" || request = "type" then width else None);
  let problem source (d : Diagnostic.t) =
    s.why <- Some d.why;
    problem source d
  in
  match request with
  | "eval" -> (
      match eval_source s arg with
      | Ok outcomes ->
          List.iter (push_result s) s.results;
          List.map (fun o -> Outcome o) outcomes @ List.map (fun n -> Note n) s.notes
      | Error d -> [ problem arg d ])
  | "peek" -> (
      (* A value for the REPL to open: evaluated, but not kept as *1. *)
      match eval_source s arg with
      | Ok outcomes -> List.map (fun o -> Outcome o) outcomes
      | Error d -> [ problem arg d ])
  | "again" ->
      s.acts <- false;
      ignore (check s arg);
      if s.acts then [ not_asked ] else respond s "peek" arg
  | "check" -> (
      match check s arg with
      | Ok outcomes -> List.map (fun o -> Outcome o) outcomes
      | Error d -> [ problem arg d ])
  | "dir" ->
      List.map
        (fun l -> Note l)
        (List.filter (( <> ) "") (String.split_on_char '\n' (dir s arg)))
  | "type" -> (
      match type_of_source s arg with
      | Ok ty -> [ Note ty ]
      | Error d -> [ problem arg d ])
  | "doc" -> (
      match doc s arg with
      | Some text -> [ Note text ]
      | None -> [ refused (Printf.sprintf "no definition named `%s`" arg) ])
  | "save" -> [ Note (export s) ]
  | "why" -> (
      match Option.map Why.explain s.why with
      | Some (Some text) -> [ Note text ]
      | Some None -> [ refused "the last error has no long form yet" ]
      | None -> [ refused "no error yet" ])
  | _ -> [ refused ("unknown request " ^ request) ]

(* A page's answers to vastra serve, as parts: a line each, its strings as OCaml
   writes them. *)
let decode text =
  let part line =
    Scanf.sscanf line "%s %[^\n]" (fun kind rest ->
        let read format = Scanf.sscanf rest format in
        match kind with
        | "defined" -> read "%S %S" (fun name ty -> Outcome (Defined { name; ty }))
        | "evaluated" -> read "%S %S" (fun value ty -> Outcome (Evaluated { value; ty }))
        | "declared" -> read "%S" (fun t -> Outcome (Declared t))
        | "problem" ->
            read "%S %S %d %d %S %S" (fun label message start stop notes text ->
                let notes = if notes = "" then [] else String.split_on_char '\n' notes in
                Problem { label; message; start; stop; others = []; notes; text })
        | "note" -> read "%S" (fun t -> Note t)
        | _ -> read "%S" (fun t -> Output t))
  in
  List.map part (List.filter (( <> ) "") (String.split_on_char '\n' text))
