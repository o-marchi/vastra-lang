(* A tree-walking interpreter for type-checked programs. Meeting a value of the
   wrong kind is a bug in the language, reported as an internal error.

   Global names are looked up when used (late binding), in [globals], by the
   key the session gave the code: the cell of the version of the name it was
   checked against. *)

open Value

(* [globals] are those of the closure running: a page can hold several sessions,
   and the browser calls back into any of them. *)
type t = { mutable depth : int; mutable globals : Value.t ref Env.t ref }

let internal span message = Diagnostic.fail (Diagnostic.bug span message)

let global ev span key =
  match Env.find_opt key !(ev.globals) with
  | Some cell -> cell
  | None -> internal span ("unknown name " ^ key)

(* A local holds each type the running generic function was told, under a name
   no program can write. The names are made once: [num] runs for every literal
   in generic code. *)
let told =
  let names = Dynarray.create () in
  fun v ->
    for i = Dynarray.length names to v do
      Dynarray.add_last names ("'" ^ string_of_int i)
    done;
    Dynarray.get names v

(* [t], with the types told to the functions around it. *)
let type_ locals t =
  let var = function
    | Types.Var v as t -> (
        match List.assoc_opt (told v) locals with
        | Some (Told n) -> Ast.type_told n
        | _ -> t)
    | t -> t
  in
  if Types.has_var t then Types.map_type var t else t

let num span locals : Ast.num -> Ast.num = function
  | Known _ as n -> n
  | Other t -> Ast.told_with [] (Other (type_ locals t))
  | Hidden v -> (
      match List.assoc_opt (told v) locals with
      | Some (Told n) -> n
      | _ -> internal span "a type no one told")

(* The types a generic name is used at. *)
let types (e : Ast.expr) locals =
  match e.typed with Use (ns, _) -> List.map (num e.span locals) ns | _ -> []

(* A function generic over what it is told waits for the types it is used at. *)
let generic (fn : Ast.expr) locals closure =
  match fn.typed with
  | Generic (vars, _) ->
      Generic
        (fun types -> closure (List.map2 (fun v t -> (told v, Told t)) vars types @ locals))
  | _ -> closure locals

(* What the clause of a match on types is given, if it takes its value. *)
let taken ev locals v (value, takes) =
  let shape n args =
    match Env.find_opt ("'" ^ n) !(ev.globals) with
    | Some { contents = Told n } -> Some (Types.given args (Ast.type_told n))
    | _ -> None
  in
  let its, v = Value.of_error (type_ locals value) v in
  Option.map (fun _ -> v) (Types.fit ~shape its (type_ locals takes))

(* The bindings [p] makes when it matches [v], innermost first. *)
let rec matches (p : Ast.pattern) v binds =
  match (p.pat, v) with
  | PWild, _ -> Some binds
  | PVar name, _ -> Some ((name, v) :: binds)
  | PInt a, v -> if is_whole a v then Some binds else None
  | PFloat a, Float b -> if a = b then Some binds else None
  | PStr a, Str b -> if a = b then Some binds else None
  | PBool a, Bool b -> if a = b then Some binds else None
  | PCtor (name, ps), Ctor (name', vs) when name = name' -> all ps vs binds
  | PVector ps, Vector vs when List.length ps = Array.length vs ->
      all ps (Array.to_list vs) binds
  | _ -> None

and all ps vs binds =
  List.fold_left2 (fun acc p v -> Option.bind acc (matches p v)) (Some binds) ps vs

let steps here =
  Util.map_in_order (function
    | Ast.Key (k, _) -> Value.Key k
    | Ast.At x -> Value.At (here x))

let field span key = function
  | Record fields -> ( try Value.field key fields with Internal m -> internal span m)
  | _ -> internal span "reading a key from a value that is not a map"

(* Whether a set or an update copies the vector or map at step [k] of its path. *)
let copies (e : Ast.expr) k =
  match !(e.copies) with None -> true | Some cs -> List.mem (Ast.Level k) cs

(* What a call is given, with the copies placed before it, or before a
   function made: of parts of the file's state it may change, and of parts
   of its arguments it writes. A call the checker hasn't seen copies all it
   gives. *)
let given ev (e : Ast.expr) args =
  match !(e.copies) with
  | None -> List.map copied_all args
  | Some [] -> args
  | Some cs ->
      List.iter
        (function
          | Ast.State (x, p) ->
              let cell = global ev e.span x in
              cell := copied !cell p
          | _ -> ())
        cs;
      List.mapi
        (fun i a ->
          List.fold_left
            (fun a -> function
              | Ast.Arg (j, p) when i = j -> copied a p
              | Each j when i = j -> copied_all a
              | _ -> a)
            a cs)
        args

(* A closure's body scope: its captured locals, its own name, its arguments. *)
let scope f (c : closure) args =
  let s = match c.name with Some n -> (n, f) :: c.locals | None -> c.locals in
  List.fold_left2 (fun s (p : Ast.binding) a -> (p.name, a) :: s) s c.lambda.params args

(* Set by the REPL's terminal on Ctrl+C: the evaluation stops, and its
   submission is undone like a failed one. *)
let stop = Atomic.make false

(* The origin and text of the code running now: a runtime error's spans are
   in it, and a function from another file or submission brings its own. *)
let source : (string * string) option ref = ref None

let stopped () =
  Diagnostic.fail
    (Diagnostic.make ~why:"stopped" Runtime Diagnostic.nowhere
       "the evaluation was stopped (Ctrl+C)"
    |> Diagnostic.note "nothing from this submission is kept")

(* Set by the session: what to do before a top-level task waits. *)
let waiting = ref ignore

(* The top-level line that runs a task: the running its task has, and which of
   its own @s was reached, in its source. *)
type line = {
  running : Value.running;
  own : Ast.expr list;
  mutable at : Reader.span;
  its : (string * string) option;
}

let line = ref None

let rec own_awaits (e : Ast.expr) =
  match e.kind with
  | Task_of _ -> [ e ]
  | Fn _ when e.origin <> Some "@" -> []
  | _ -> List.concat_map own_awaits (Ast.children e)

(* [d] at [span] of the running code, with the call of the top-level line that reached
   it. What `later` or a handler runs has none. *)
let reached (d : Diagnostic.t) span =
  let d = { d with span } in
  match !line with
  | Some { running; at; its = Some (file, text) as its; _ } when !Value.current == running
    ->
      if !source = its then
        if at.start <= span.start && span.stop <= at.stop then d
        else Diagnostic.mark at "reached from here" d
      else if file = "repl" then d (* the line just typed *)
      else
        let line = Diagnostic.line text at.start in
        Diagnostic.note (Printf.sprintf "reached from line %d of %s" line file) d
  | _ -> d

(* Runs a top-level task. Natively the timers run until it ends, so the
   next line waits for it; a page can't wait here, and gives None for a task
   that ends later. Ctrl+C stops it. *)
let run_top r run =
  let outcome = ref None in
  Value.within r (fun () -> run (fun o -> outcome := Some o));
  if !outcome = None && Clock.pending () then (
    !waiting ();
    Clock.run ~until:(fun () -> !outcome <> None || Atomic.get stop) ());
  if Atomic.get stop then (
    Value.stop r;
    stopped ());
  !outcome

(* The limit keeps clear of the end of OCaml's own stack. Each collection of young
   values reads all of the stack, so past [deep] they come less often: with OCaml's
   usual room for young values, a function that never ends took minutes to stop. *)
let deep = 100_000 and max_depth = 1_000_000

let deeper depth span =
  if depth = deep then Gc.set { (Gc.get ()) with minor_heap_size = 8_000_000 };
  if depth >= max_depth then Diagnostic.fail (Diagnostic.too_deep span)

(* A nested evaluation: counts towards the depth limit. Every call evaluates
   its function here, so a loop of tail calls also meets [stop]. *)
let rec eval ev (e : Ast.expr) locals =
  if Atomic.get stop then stopped ();
  if ev.depth >= deep then deeper ev.depth e.span;
  ev.depth <- ev.depth + 1;
  (* No need to restore on errors: an evaluator is dropped after one. A tail
     call in [run] may move into another file's function, so its globals and
     source come back here. Writing only on a change keeps OCaml's write
     barrier out of the common case. *)
  let globals = ev.globals and here = !source in
  let v = run ev e locals in
  if ev.globals != globals then ev.globals <- globals;
  if !source != here then source := here;
  ev.depth <- ev.depth - 1;
  v

(* Calls to [run] in tail position are OCaml tail calls: a tail call in Vastra
   continues here without growing the stack. *)
and run ev (e : Ast.expr) locals =
  let here x = eval ev x locals in
  match e.kind with
  | Int n | Hex n -> ( match e.typed with Literal t -> literal (num e.span locals t) n | _ -> Int n)
  | Float f -> Float f
  | Bool b -> Bool b
  | Str s -> Str s
  | Keyword k -> Keyword k
  | Var name -> (
      match (e.typed, List.assoc_opt name locals) with
      | In_module m, _ -> Value.in_module m !(global ev e.span name)
      | Told_type shape, _ -> Json.told shape !(global ev e.span name)
      | _, Some (Generic g) -> g (types e locals)
      | _, Some v -> v
      | _, None -> (
          (* Stored, a global function still follows its redefinitions. *)
          let cell = global ev e.span name in
          match !cell with
          | Closure _ | Builtin _ | Generic _ -> Global (cell, types e locals)
          | v -> v))
  | Vector items -> Vector (Array.of_list (Util.map_in_order here items))
  | Record fields ->
      Record (Array.of_list (Util.map_in_order (fun (k, v) -> (k, here v)) fields))
  | Get { key; record } -> field e.span key (here record)
  | Read { target; path } -> (
      let v = here target in
      let path = steps here path in
      try Value.get v path with Internal m -> internal e.span m)
  | Set { target; path; value } -> (
      let v = here target in
      let path = steps here path in
      try Value.change ~copies:(copies e) ~adds:true v path (fun _ -> here value)
      with Internal m -> internal e.span m)
  | Update { target; path; func } -> (
      let v = here target in
      let path = steps here path in
      let f = here func in
      try
        Value.change ~copies:(copies e) ~adds:false v path (function
          | Some old -> apply ev f (given ev e [ old ]) e.span
          | None -> internal e.span "update added a step")
      with Internal m -> internal e.span m)
  | Change { target = { kind = Var key; _ }; value } ->
      let v = here value in
      let cell = global ev e.span key in
      Option.iter (fun l -> Value.assigned := Some ((cell, !cell) :: l)) !Value.assigned;
      cell := v;
      Unit
  | Change _ -> internal e.span "set! of what is not a name"
  | Send x ->
      Value.send (here x);
      Unit
  | Fn lambda ->
      ignore (given ev e []);
      let source = !source in
      generic e locals (fun locals ->
          Closure { name = None; lambda; locals; globals = ev.globals; source })
  | Await _ -> internal e.span "@ that Lift did not pull out"
  | Copy _ -> internal e.span "a copy written in for a printer"
  | Task_of x -> (
      Option.iter (fun l -> if List.memq e l.own then l.at <- e.span) !line;
      match !(x.copies) with
      | Some copies when List.mem Ast.Once copies -> Builtins.at_once (here x)
      | _ -> here x)
  | Run x -> (
      match run_line ev x locals with
      | Some v -> v
      | None ->
          Diagnostic.fail
            (Diagnostic.make Runtime e.span
               "a definition whose task finishes later (in a page) is not supported yet"))
  (* The interpreter runs a par/let's bindings one at a time. *)
  | Let { bindings = [ (b, ({ kind = Fn lambda; _ } as fn)) ]; body; how = Recursive } ->
      ignore (given ev fn []);
      let source = !source in
      let closure locals =
        Closure { name = Some b.name; lambda; locals; globals = ev.globals; source }
      in
      run ev body ((b.name, generic fn locals closure) :: locals)
  | Let { bindings; body; _ } | Par_let { bindings; body } ->
      let s =
        List.fold_left
          (fun s ((b : Ast.binding), v) -> (b.name, eval ev v s) :: s)
          locals bindings
      in
      run ev body s
  | If { condition; then_branch; else_branch } -> (
      match here condition with
      | Bool true -> run ev then_branch locals
      | Bool false -> run ev else_branch locals
      | _ -> internal condition.span "if condition is not a Bool")
  | Match { scrutinee; clauses } ->
      let v = here scrutinee in
      let rec first = function
        | [] -> internal e.span "no clause matched"
        | ((p : Ast.pattern), (body : Ast.expr)) :: rest -> (
            let given = Option.fold p.takes ~none:(Some v) ~some:(taken ev locals v) in
            match (Option.bind given (fun v -> matches p v []), body.kind) with
            | None, _ -> first rest
            | Some binds, If { condition; then_branch; else_branch = { kind = Pass; _ } }
              ->
                let locals = binds @ locals in
                if eval ev condition locals = Bool true then run ev then_branch locals
                else first rest
            | Some binds, _ -> run ev body (binds @ locals))
      in
      first clauses
  | Pass -> internal e.span "a clause that passes, on its own"
  | Platform _ -> internal e.span "a platform the checker did not choose for"
  | Quote n -> Form (at_site n)
  | Quasi q ->
      let made form = made ~default:e.span form in
      let as_form = function
        | Form n -> n
        | _ -> internal e.span "~ of a value that is not a Form"
      in
      let rec template = function
        | Ast.Leaf n -> at_site n
        | Unquote x -> as_form (here x)
        | Coll (coll, items) ->
            let items =
              List.concat_map
                (function
                  | Ast.Item q -> [ template q ]
                  | Splice x -> (
                      match here x with
                      | Vector v -> List.map as_form (Array.to_list v)
                      | _ -> internal e.span "~@ of a value that is not a vector"))
                items
            in
            let rec pairs = function k :: v :: rest -> (k, v) :: pairs rest | _ -> [] in
            made
              (match coll with
              | CList -> List items
              | CVector -> Vector items
              | CMap -> Map (pairs items))
      in
      Form (template q)
  | Call _ when e.origin <> None && Ast.delayed e <> None ->
      let body = Option.get (Ast.delayed e) in
      let globals = ev.globals and source = !source in
      let copies = Option.value !(e.copies) ~default:[] in
      let copy locals = function
        | Ast.Rerun { name; keys; all } ->
            let v = List.assoc name locals in
            (name, if all then copied_all v else copied v keys) :: locals
        | _ -> locals
      in
      let run once k =
        let locals = if once then locals else List.fold_left copy locals copies in
        Builtins.run_task (eval_from ev globals source body locals) k
      in
      if copies = [] then Task (run true) else Builtins.rerun run
  | Call { func; args } -> (
      let f = match here func with Global (cell, types) -> at !cell types | f -> f in
      let args = given ev e (Util.map_in_order here args) in
      match f with
      | Closure c ->
          if ev.globals != c.globals then ev.globals <- c.globals;
          if !source != c.source then source := c.source;
          run ev c.lambda.body (scope f c args)
      | _ -> apply ev f args e.span)

and apply ev f args span =
  match f with
  | Global (cell, types) -> apply ev (at !cell types) args span
  | Closure c -> eval_from ev c.globals c.source c.lambda.body (scope f c args)
  (* The error of a task that stops the program says where: here. *)
  | Builtin { builtin_name = "result/or-stop"; run } -> (
      match (args, run args) with
      | Ctor ("Err", _) :: _, Task stop ->
          let here = !source in
          Task
            (fun k ->
              try stop k
              with Diagnostic.Error d ->
                source := here;
                raise (Diagnostic.Error (reached d span)))
      | _, task -> task)
  | Builtin b -> ( try b.run args with Internal m -> internal span m)
  | Keyword k -> (
      match args with
      | [ r ] -> field span k r
      | _ -> internal span "a keyword applied to more than one value")
  | _ -> internal span "calling a value that is not a function"

(* The value that the task of the top-level line [e] gives. *)
and run_line ev (e : Ast.expr) locals =
  let running = Value.running () in
  line := Some { running; own = own_awaits e; at = e.span; its = !source };
  match eval ev e locals with
  | Task run -> run_top running run
  | _ -> internal e.span "running what is not a task"

(* The value of code from elsewhere, with its globals and its source. *)
and eval_from ev globals from body locals =
  let was = ev.globals and here = !source in
  ev.globals <- globals;
  source := from;
  let v = eval ev body locals in
  ev.globals <- was;
  source := here;
  v

let eval_def ev name (value : Ast.expr) =
  match value.kind with
  | Fn lambda ->
      (* A generic function is made at each use: it keeps where it was defined. *)
      let source = !source in
      generic value [] (fun locals ->
          Closure { name = Some name; lambda; locals; globals = ev.globals; source })
  | _ -> eval ev value []
