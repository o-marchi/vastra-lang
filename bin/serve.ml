(* vastra serve: developing a page. A folder, served to this machine only; a
   page that asks for counter.js beside counter.vas gets the program printed by
   this command, with a bootstrap that connects back (/.vastra/live): the page
   hears when a file it loaded is saved, once it checks, and runs what is typed
   at the REPL this terminal runs. *)

open Vastra
open Terminal
module H = Tiny_httpd

(* Every file a page loaded, by the path it asked for: the file and when it was
   last saved. Every message to the pages, in order, for all (None) or one. The
   connected pages, newest first, each with when its tab last came to the front,
   and the pages' answers to the REPL. *)
let watched : (string, string * float) Hashtbl.t = Hashtbl.create 16
let messages : (int option * string) Dynarray.t = Dynarray.create ()
let pages = ref []
let answers : (int, string) Hashtbl.t = Hashtbl.create 4
let lock = Mutex.create ()
let count = ref 0 (* numbers requests *)

let fresh () =
  incr count;
  !count

(* Printed on its own line, above the REPL's input. *)
let announce = Repl.announce

(* Each .vas file of a program a page runs, which serve checks before the page
   has it: its address, the folder of the page that asked, which its modules
   are beside, the last version that passed in this run, and the files its
   last check read. *)
type program = {
  path : string;
  base : string;
  mutable good : string option;
  mutable reads : string list;
}

let programs : (string, program) Hashtbl.t = Hashtbl.create 8

(* The files whose last check failed, oldest first, each with its error as the
   live area shows it. One check at a time: checking sets the runtime's
   globals. *)
let broken = ref []
let checking = Mutex.create ()

let inside folder file =
  let n = String.length folder + 1 in
  if String.starts_with ~prefix:(folder ^ "/") file then
    String.sub file n (String.length file - n)
  else file

(* As `vastra build --js` checks a program: the file on its own, with the files
   it requires, and nothing typed at the prompt. A file another requires may run
   only natively. *)
let check file p =
  let s = Session.create ~base_dir:p.base () in
  s.check_only <- true;
  s.run_tasks <- true;
  s.platform <- "js";
  let reads = ref [] in
  (Session.read :=
     fun path ->
       reads := path :: !reads;
       In_channel.with_open_bin path In_channel.input_all);
  (* A macro runs while checking; a Ctrl+C was for the REPL. *)
  Atomic.set Eval.stop false;
  let source =
    try In_channel.with_open_bin file In_channel.input_all with Sys_error _ -> ""
  in
  let required = Hashtbl.fold (fun _ q r -> r || List.mem file q.reads) programs false in
  let aside = required && not (List.mem "js" (Session.runs_on source)) in
  let result = Session.eval_source ~aside ~file:(inside p.base file) s source in
  p.reads <- !reads;
  (source, result)

(* Each page program printed with --live, by its file: a session that has
   checked what the page runs, so it takes each save and what is typed at the
   prompt as the page's own session would; what the page's vastra part gives;
   the top-level expressions it ran; what its prompt took; and what was
   typed there, printed. *)
type live = {
  session : Session.t;
  kept : string list;
  expressions : (string option * string) list;
  mutable typed : string list;
  printed : (Digest.t, string) Hashtbl.t;
}

let lives : (string, live) Hashtbl.t = Hashtbl.create 4

(* The folder served, and the address there of what [p] imports. *)
let root = ref ""
let imported p = Packages.address ~root:!root p.base

(* Prints the program in [vas] with --live, and remembers it as the page has it. *)
let print_live p vas source =
  Mutex.protect checking (fun () ->
      Result.map
        (fun (live : Vastra_javascript.live) ->
          let s = Session.create ~base_dir:p.base () in
          s.check_only <- true;
          s.run_tasks <- true;
          s.platform <- "js";
          ignore (Session.eval_source ~file:(inside p.base vas) s source);
          s.elsewhere <- true;
          Hashtbl.replace lives vas
            {
              session = s;
              kept = live.kept;
              expressions = s.expressions;
              typed = [];
              printed = Hashtbl.create 8;
            };
          live.file)
        (Vastra_javascript.live ~address:(imported p) vas source))

(* What a save of [saved] sends the pages that run [vas] printed: the code that
   runs what changed, keeping the values whose lines didn't, as the page's
   session would; or why they must load it again. None when no page runs it
   printed. *)
(* `a`, `b` *)
let quoted ns = String.concat ", " (List.map (Printf.sprintf "`%s`") ns)

let changes vas saved =
  Mutex.protect checking (fun () ->
      (* Pages whose program requires [saved] load it again. *)
      let readers =
        Hashtbl.fold
          (fun v _ acc ->
            match Hashtbl.find_opt programs v with
            | Some p when List.mem saved p.reads -> (v, p) :: acc
            | _ -> acc)
          lives []
      in
      match (Hashtbl.find_opt lives vas, Hashtbl.find_opt programs vas) with
      | Some l, Some p when saved = vas -> (
          let source = In_channel.with_open_bin vas In_channel.input_all in
          let s = l.session in
          s.definitions_only <- true;
          let result = Session.eval_source ~file:(inside p.base vas) s source in
          s.definitions_only <- false;
          let again = function
            | Error _, _ -> Error "the running page cannot take it"
            | _, Error why -> Error why
            | _ when s.changed <> [] -> Error (quoted s.changed ^ " changed type")
            | _ when s.expressions <> l.expressions ->
                Error "a top-level expression changed"
            | Ok _, Ok (live : Vastra_javascript.live) ->
                let why = "it needs code the page started without" in
                Option.to_result ~none:why (live.again l.kept s.fresh)
          in
          let name = inside p.base vas in
          let live = Vastra_javascript.live ~address:(imported p) vas source in
          match again (result, live) with
          | Ok code -> Some (Ok (name, code, s.restarted, s.notes))
          | Error why ->
              Hashtbl.remove lives vas;
              Some (Error (name, why)))
      | _ when readers <> [] ->
          List.iter (fun (v, _) -> Hashtbl.remove lives v) readers;
          let names = List.map (fun (v, p) -> inside p.base v) readers in
          let p = snd (List.hd readers) in
          Some (Error (String.concat ", " names, inside p.base saved ^ " changed"))
      | _ -> None)

let position source i =
  let line_start = String.rindex_from_opt source (i - 1) '\n' in
  let start = Option.fold ~none:0 ~some:succ line_start in
  let column = Diagnostic.char_count source start i + 1 in
  Printf.sprintf "%d:%d" (Diagnostic.line source i) column

(* Takes [file] as it is now if it and the files that read it check; otherwise
   it is broken. Gives the files whose version changed, or the line saying why
   it wasn't taken and its error if that is new. *)
let take file =
  Mutex.protect checking (fun () ->
      let readers =
        Hashtbl.fold
          (fun f p fs -> if f <> file && List.mem file p.reads then f :: fs else fs)
          programs []
      in
      let checked =
        List.map
          (fun f ->
            let p = Hashtbl.find programs f in
            (f, p, check f p))
          (file :: readers)
      in
      let failed = function
        | f, p, (source, Error d) -> Some (f, p, source, d)
        | _ -> None
      in
      match List.find_map failed checked with
      | None ->
          let passed (f, _) = List.mem f (file :: readers) in
          (* With a page open, its reload says so. *)
          if !pages = [] then
            List.iter
              (fun (f, _) ->
                if List.mem f (file :: readers) then
                  announce (inside (Hashtbl.find programs f).base f ^ ": taken"))
              !broken;
          broken := List.filter (fun b -> not (passed b)) !broken;
          Ok
            (List.filter_map
               (fun (_, p, (source, _)) ->
                 let changed = p.good <> Some source in
                 p.good <- Some source;
                 if changed then Some p.path else None)
               checked)
      | Some (f, p, source, d) ->
          (* Named as the page names them: from its folder. *)
          let name, source =
            match d.file with
            | Some (other, source) -> (inside p.base other, source)
            | None -> (inside p.base f, source)
          in
          let error = Diagnostic.render { d with file = Some (name, source) } "" "" in
          let fresh = List.assoc_opt file !broken <> Some error in
          broken :=
            if List.mem_assoc file !broken then
              List.map (fun (g, e) -> (g, if g = file then error else e)) !broken
            else !broken @ [ (file, error) ];
          let saved = inside (Hashtbl.find programs file).base file in
          let at () =
            let at = position source (Diagnostic.floor_boundary source d.span.start) in
            if name = saved then "at " ^ at else "in " ^ name ^ " at " ^ at
          in
          Error
            ( (if d.span.start < 0 then saved ^ ": not taken"
               else Printf.sprintf "%s: not taken, an error %s" saved (at ())),
              if fresh then Some error else None ))

(* The address pages are served at, how many saves reached them, and whether
   one has ever connected: what the status line says besides the pages. *)
let address = ref ""
let saves = ref 0
let seen = ref false

(* Each page's address as served, for the top row: counter/, about.html. *)
let names : (int, string) Hashtbl.t = Hashtbl.create 8

(* The program each page that runs one printed runs, its file. *)
let runs : (int, string) Hashtbl.t = Hashtbl.create 8

(* The page the REPL talks to: the one that came to the front last; of equals,
   the newest. Under [lock]. *)
let answering () =
  match !pages with
  | [] -> None
  | first :: rest ->
      let latest (p, t) (p', t') = if t' > t then (p', t') else (p, t) in
      Some (fst (List.fold_left latest first rest))

(* The top row's creature and words, from the pages and files. A
   [message] is for when there is no terminal: it prints, as it always has. *)
let tell ?pass ?message () =
  let open_, name =
    Mutex.protect lock (fun () ->
        let name = Option.bind (answering ()) (Hashtbl.find_opt names) in
        (List.length !pages, Option.value name ~default:""))
  in
  let words parts = String.concat " · " (List.filter (( <> ) "") parts) in
  let tabs = if open_ > 1 then Printf.sprintf "%d tabs" open_ else "" in
  let saved = if !saves > 0 then Printf.sprintf "↺ %d" !saves else "" in
  let pose, said =
    match !broken with
    | _ when open_ = 0 ->
        if !seen then (Creature.Asleep, words [ "every tab closed"; "open " ^ !address ])
        else (Waving, words [ "waiting for a page"; "open " ^ !address ])
    | (file, _) :: _ ->
        let file = inside (Hashtbl.find programs file).base file in
        (Drooping, words [ name; tabs; saved; "the page keeps the last good " ^ file ])
    | [] -> (Resting, words [ name; tabs; saved ])
  in
  Repl.tell_page ?pass ?message pose said

(* The live area shows the first broken file's error. *)
let show ?error () =
  Repl.show_broken ?error (match !broken with (_, error) :: _ -> Some error | [] -> None)

(* Checks the watched files a few times a second (no file-watching library). A
   saved .vas file reaches the pages only once it checks. *)
let rec watch () =
  Thread.delay 0.25;
  let saved =
    Mutex.protect lock (fun () ->
        let saved = ref [] in
        Hashtbl.filter_map_inplace
          (fun path (file, time) ->
            match (Unix.stat file).st_mtime with
            | t when t <> time ->
                saved := (path, file) :: !saved;
                Some (file, t)
            | _ -> Some (file, time)
            | exception Unix.Unix_error _ -> Some (file, time))
          watched;
        !saved)
  in
  let send kind path =
    Mutex.protect lock (fun () -> Dynarray.add_last messages (None, kind ^ "\n" ^ path))
  in
  let program file = Mutex.protect checking (fun () -> Hashtbl.mem programs file) in
  List.iter
    (fun (path, file) ->
      if not (program file) then send "reload" path
      else
        match take file with
        | Ok changed ->
            show ();
            let real path =
              Mutex.protect lock (fun () -> Hashtbl.find_opt watched path)
            in
            List.iter
              (fun path ->
                match Option.bind (real path) (fun (vas, _) -> changes vas file) with
                | Some (Ok (name, code, restarted, notes)) ->
                    send "code" (path ^ "\n" ^ code);
                    announce
                      (String.concat "\n"
                         ((if restarted = [] then name ^ ": reloaded, state kept"
                           else
                             Printf.sprintf "%s: reloaded; %s started again" name
                               (quoted restarted))
                         :: notes))
                | Some (Error (name, why)) ->
                    send "vas" path;
                    announce (Printf.sprintf "%s: started again, because %s" name why)
                | None -> send "vas" path)
              (path :: List.filter (( <> ) path) changed);
            incr saves;
            tell ~pass:(Spinning, 1.) ()
        | Error (line, error) ->
            tell ~message:line ();
            show ?error ())
    saved;
  watch ()

(* This run of serve, which a page names when it connects: one left open from
   an earlier run is told to reload, since this run doesn't know what it runs. *)
let build = Digest.to_hex (Digest.string (string_of_float (Unix.gettimeofday ())))

(* Pages whose goodbye came before their connection did, as it may. *)
let gone : (int, unit) Hashtbl.t = Hashtbl.create 4

let forget page =
  Mutex.protect lock (fun () ->
      pages := List.filter (fun (p, _) -> p <> page) !pages;
      Hashtbl.remove names page;
      Hashtbl.remove runs page);
  tell ()

(* Counts the page [me], unless it has gone already: the messages there were
   before it, and how many pages are open. *)
let connect me ~name ?program front =
  Mutex.protect lock (fun () ->
      if Hashtbl.mem gone me then None
      else (
        pages := (me, front) :: !pages;
        Hashtbl.replace names me name;
        let program = Option.bind program (Hashtbl.find_opt watched) in
        Option.iter (fun (vas, _) -> Hashtbl.replace runs me vas) program;
        Some (Dynarray.length messages, List.length !pages)))

(* The connection of the page [me]: its messages since it connected, and now
   and then a ping, whose failure ends a connection the page has closed. *)
let live me (module Page : H.SERVER_SENT_GENERATOR) (start, open_) =
  seen := true;
  tell ~pass:(Cheering, 1.5)
    ~message:
      (if open_ = 1 then "page connected"
       else
         Printf.sprintf
           "page connected (%d open: the REPL talks to the one you last looked at)" open_)
    ();
  let rec loop seen quiet =
    Thread.delay 0.1;
    let next =
      Mutex.protect lock (fun () ->
          List.init (Dynarray.length messages - seen) (fun i -> Dynarray.get messages (seen + i)))
    in
    List.iter
      (fun (page, data) -> if page = None || page = Some me then Page.send_event ~data ())
      next;
    if next <> [] then loop (seen + List.length next) 0
    else if quiet = 50 then (
      Page.send_event ~data:"ping" ();
      loop seen 0)
    else loop seen (quiet + 1)
  in
  (try loop start 0 with _ -> ());
  forget me

(* Waits for [page]'s answer to request [id]. A page that closes before
   answering (its bye, or a failed ping) ends the wait at once. What it ran is
   not known, so an evaluation is run again only if you say so, in a tab still
   open. A page can't be stopped from here, so Ctrl+C ends the wait alone. *)
let rec waited request (id, page) tries =
  let closed () =
    let left = Mutex.protect lock (fun () -> !pages <> []) in
    if left && String.starts_with ~prefix:"eval" request then Repl.offer_again ();
    [ Session.refused
        ("the tab closed before answering, so what it ran is not known"
        ^ if left then "; another tab is open" else "") ]
  in
  match
    Mutex.protect lock (fun () ->
        (Hashtbl.find_opt answers id, List.mem_assoc page !pages))
  with
  | Some answer, _ -> Session.decode answer
  | None, false -> closed ()
  | None, true when Atomic.get Eval.stop ->
      [ Session.refused "stopped waiting for the page, which goes on evaluating" ]
  | None, true when tries = 0 -> [ Session.refused "the page did not answer" ]
  | None, true ->
      Thread.delay 0.01;
      waited request (id, page) (tries - 1)

(* [arg], typed at the prompt of a page that runs [vas] printed, as the page
   runs it, after what its prompt took before; once for each, as the REPL asks
   again for a result it holds. *)
let printed_entry l p vas source arg ~peek =
  let key =
    let typed = string_of_int (List.length l.typed) in
    Digest.string (String.concat "\000" [ source; arg; typed; string_of_bool peek ])
  in
  match Hashtbl.find_opt l.printed key with
  | Some code -> Ok code
  | None -> (
      let address = imported p in
      match Vastra_javascript.live ~typed:l.typed ~entry:arg ~address vas source with
      | Error why -> Error why
      | Ok live -> (
          match live.typed l.kept ~kept:(not peek) with
          | None ->
              Error "this needs code the page started without"
          | Some code ->
              if Hashtbl.length l.printed > 64 then Hashtbl.reset l.printed;
              Hashtbl.replace l.printed key code;
              Ok code))

(* The parts serve's session gave an evaluation, each expression's with the
   value the page gave it. *)
let rec filled (parts : Session.part list) (given : Session.part list) =
  match (parts, given) with
  | Outcome (Evaluated { ty; _ }) :: rest, Outcome (Evaluated { value; _ }) :: more ->
      Session.Outcome (Evaluated { value; ty }) :: filled rest more
  | part :: rest, given -> part :: filled rest given
  | [], _ -> []

(* What a page that runs [vas] printed answers to an evaluation: serve's
   session of it, which runs nothing, checks and types what was typed, and the
   page runs it printed and gives the values. *)
let typed_answer page vas request arg =
  let width =
    match String.index_opt request ' ' with
    | Some i -> String.sub request i (String.length request - i)
    | None -> ""
  in
  let again = request = "again" in
  let peek = again || String.starts_with ~prefix:"peek" request in
  let problem = function Session.Problem _ -> true | _ -> false in
  let checked =
    Mutex.protect checking (fun () ->
        match (Hashtbl.find_opt lives vas, Hashtbl.find_opt programs vas) with
        | Some l, Some ({ good = Some source; _ } as p) -> (
            let s = l.session in
            let state = s.state in
            (* Checked as a peek: what becomes *1 waits for the page's answer. *)
            let asked = if again then request else "peek" ^ width in
            let parts = Session.respond s asked arg in
            let asked = (s.results, (if peek then [] else s.notes), s.changed) in
            if List.exists problem parts then Error parts
            else
              match printed_entry l p vas source arg ~peek with
              | Error why -> Error [ Session.refused why ]
              | Ok code ->
                  let at = List.length l.typed in
                  if not peek then l.typed <- l.typed @ [ arg ];
                  Ok (l, at, state, parts, asked, code))
        | _ -> Error [ Session.refused "this page's program is not known yet" ])
  in
  match checked with
  | Error parts -> parts
  | Ok (l, at, state, parts, (results, notes, changed), code) ->
      let id = fresh () in
      Mutex.protect lock (fun () ->
          Dynarray.add_last messages (Some page, Printf.sprintf "run\n%d\n%s" id code));
      let outcome = function Session.Outcome _ -> true | _ -> false in
      (* An evaluation may wait for as long as its task takes. *)
      let tries = if peek then 1000 else -1 in
      let given, others = List.partition outcome (waited request (id, page) tries) in
      if List.exists problem others then (
        (* What failed in the page is kept nowhere, as a failed submission isn't. *)
        Mutex.protect checking (fun () ->
            l.session.state <- state;
            l.session.globals := state.values;
            l.typed <- List.filteri (fun i _ -> i <> at) l.typed);
        others)
      else (
        if not peek then
          Mutex.protect checking (fun () ->
              List.iter (Session.push_result l.session) results);
        let kept =
          if changed = [] then []
          else
            [ Printf.sprintf
                "note: %s changed type; the running program keeps the version it started \
                 with (save the file to start it again)"
                (quoted changed) ]
        in
        others @ filled parts given @ List.map (fun n -> Session.Note n) (notes @ kept))

(* What a page that runs [vas] printed answers to the REPL: an evaluation as
   above, :dir with the page's values, the rest serve's session alone. *)
let printed_answer page vas request arg =
  let session () = Option.map (fun l -> l.session) (Hashtbl.find_opt lives vas) in
  let unknown = [ Session.refused "this page's program is not known yet" ] in
  match List.hd (String.split_on_char ' ' request) with
  | "eval" | "peek" | "again" -> typed_answer page vas request arg
  | "dir" ->
      let names =
        Mutex.protect checking (fun () ->
            Option.fold (session ()) ~none:[] ~some:Session.changing)
      in
      let values =
        if arg <> "" || names = [] then []
        else
          List.filter_map
            (function Session.Outcome (Evaluated { value; _ }) -> Some value | _ -> None)
            (typed_answer page vas "peek" (String.concat "\n" names))
      in
      let value name =
        if List.length values <> List.length names then None
        else List.assoc_opt name (List.combine names values)
      in
      Mutex.protect checking (fun () ->
          match session () with
          | Some s ->
              List.filter_map
                (fun l -> if l = "" then None else Some (Session.Note l))
                (String.split_on_char '\n' (Session.dir ~value s arg))
          | None -> unknown)
  | _ ->
      Mutex.protect checking (fun () ->
          match session () with Some s -> Session.respond s request arg | None -> unknown)

(* The REPL's requests (Session.respond), answered as above for the page that
   came to the front last; of equals (pages never in front, say), the newest. *)
let rec ask url request arg =
  let asked =
    Mutex.protect lock (fun () ->
        Option.map (fun page -> (page, Hashtbl.find_opt runs page)) (answering ()))
  in
  (* An evaluation given before any page has connected waits for the first
     one. The other requests (checks as you type, completion) don't: they
     would hold up the ones behind them. *)
  let rec connected () =
    Thread.delay 0.05;
    if Mutex.protect lock (fun () -> !pages <> []) then ask url request arg
    else if Atomic.get Eval.stop then
      [ Session.refused "stopped waiting for a page: nothing ran" ]
    else connected ()
  in
  match asked with
  | Some (page, Some vas) -> printed_answer page vas request arg
  | Some (_, None) -> [ Session.refused "this page's program is not known yet" ]
  | None when String.starts_with ~prefix:"eval" request ->
      (* A Ctrl+C is for what was running when it came. *)
      Atomic.set Eval.stop false;
      tell ~message:("waiting for a page: open " ^ url) ();
      connected ()
  | None -> [ Session.refused ("no page is connected yet: open " ^ url) ]

(* A page's address from its connection's Referer: http://localhost:8766/counter/
   is counter/; the folder's own page is index.html. *)
let page_name req =
  match H.Request.get_header req "referer" with
  | None -> ""
  | Some url -> (
      let host = match Term.find url "://" with Some i -> i + 3 | None -> 0 in
      let path =
        match String.index_from_opt url host '/' with
        | Some i -> String.sub url i (String.length url - i)
        | None -> "/"
      in
      match List.hd (String.split_on_char '?' path) with
      | "/" -> "index.html"
      | p -> String.sub p 1 (String.length p - 1))

let run ~port folder =
  if not (Sys.file_exists folder && Sys.is_directory folder) then (
    prerr_endline ("vastra serve: there is no folder " ^ folder);
    2)
  else
    let server = H.create ~addr:"127.0.0.1" ~port () in
    H.Dir.add_dir_path ~prefix:"" ~dir:folder server
      ~config:(H.Dir.config ~dir_behavior:Index_or_lists ());
    root := Unix.realpath folder;
    let root = !root in
    (* tiny_httpd's own check lets through a neighbour whose name starts with the
       folder's (site.txt next to site/). *)
    (* A folder's address gives its index.html in place, and is sent to the
       address ending in /, so the page's relative links resolve: what static
       hosts do. *)
    let rec file path =
      match H.Util.percent_decode path with
      | None -> `Outside
      | Some p -> (
          match Unix.realpath (Filename.concat root p) with
          | real when real <> root && not (String.starts_with ~prefix:(root ^ "/") real) ->
              `Outside
          | real when not (Sys.is_directory real) -> `File real
          | _ when String.ends_with ~suffix:"/" p -> file (path ^ "index.html")
          | _ -> `Folder
          | exception Unix.Unix_error _ -> `Missing)
    in
    (* The folder of the page asking, from its address; without one, the file's. *)
    let page_folder req real =
      let referer = H.Request.get_header req "Referer" in
      match Option.map (String.split_on_char '/') referer with
      | Some (_ :: _ :: _ :: rest) -> (
          let page = H.Util.get_non_query_path ("/" ^ String.concat "/" rest) in
          let dir =
            if String.ends_with ~suffix:"/" page then page else Filename.dirname page
          in
          let real_dir d = Unix.realpath (root ^ "/" ^ d) in
          match Option.map real_dir (H.Util.percent_decode dir) with
          | Some dir -> dir
          | None | (exception Unix.Unix_error _) -> Filename.dirname real)
      | _ -> Filename.dirname real
    in
    (* A program asked for by the name vastra build --js gives it, counter.js
       beside counter.vas: the version that passed last, printed for a page that
       takes new definitions, with the bootstrap that keeps the page in touch
       with serve. Its files are watched, so a save that checks reloads it. *)
    let printed req vas =
      let path real = "/" ^ inside root real in
      let register real =
        Mutex.protect checking (fun () ->
            if not (Hashtbl.mem programs real) then
              Hashtbl.replace programs real
                { path = path real; base = page_folder req real; good = None;
                  reads = [] });
        Mutex.protect lock (fun () ->
            if not (Hashtbl.mem watched (path real)) then
              Hashtbl.replace watched (path real) (real, (Unix.stat real).st_mtime))
      in
      register vas;
      (match take vas with Ok _ -> show () | Error (_, error) -> show ?error ());
      let p = Hashtbl.find programs vas in
      let reads = List.filter (String.starts_with ~prefix:(root ^ "/")) p.reads in
      List.iter register reads;
      let file =
        match Option.map (print_live p vas) p.good with
        | None -> Fun.id
        | Some (Ok file) -> file
        | Some (Error why) ->
            announce why;
            Fun.id
      in
      let js = Vastra_javascript.js_string in
      let files = String.concat ", " (List.map (fun f -> js (path f)) (vas :: reads)) in
      file
        (Printf.sprintf "%s\nserve(%s, [%s]);\n" Bootstrap_js.source (js build) files)
    in
    let beside path =
      match file (Filename.remove_extension path ^ ".vas") with
      | `File vas when Filename.extension path = ".js" -> Some vas
      | _ -> None
    in
    H.add_middleware server ~stage:(`Stage 1) (fun handler req ~resp ->
        let path = H.Util.get_non_query_path req.H.Request.path in
        (* While developing, the browser asks again every time. *)
        let resp r = resp (H.Response.set_header "Cache-Control" "no-store" r) in
        let javascript text =
          resp
            (H.Response.make_string ~headers:[ ("Content-Type", "text/javascript") ] text)
        in
        if beside path <> None then
          javascript (Ok (printed req (Option.get (beside path))))
        else
          match file path with
          | `Outside -> resp (H.Response.make_raw ~code:403 "outside the served folder")
          | `Folder ->
              resp (H.Response.make_void ~code:301 ~headers:[ ("Location", path ^ "/") ] ())
          | `File real ->
              let saved = (Unix.stat real).st_mtime in
              Mutex.protect lock (fun () ->
                  if not (Hashtbl.mem watched path) then
                    Hashtbl.replace watched path (real, saved));
              (* Types tiny_httpd does not know: an .svg image is drawn. *)
              let typed t = handler req ~resp:(fun r -> resp (H.Response.set_header "Content-Type" t r)) in
              (match Filename.extension real with
              (* tiny_httpd would send a folder's address to its index.html. *)
              | _ when String.ends_with ~suffix:"/" path ->
                  let html = In_channel.with_open_bin real In_channel.input_all in
                  resp
                    (H.Response.make_string ~headers:[ ("Content-Type", "text/html") ] (Ok html))
              | ".svg" -> typed "image/svg+xml"
              | ".js" | ".mjs" ->
                  let text = In_channel.with_open_bin real In_channel.input_all in
                  javascript (Ok (Packages.addressed ~root real text))
              | ".png" -> typed "image/png"
              | _ -> handler req ~resp)
          | `Missing -> handler req ~resp);
    H.add_route_server_sent_handler server
      H.Route.(exact ".vastra" @/ exact "live" @/ return)
      (fun req (module Page : H.SERVER_SENT_GENERATOR) ->
        let query = H.Request.query req in
        let number name =
          Option.value ~default:0
            (Option.bind (List.assoc_opt name query) int_of_string_opt)
        in
        if List.assoc_opt "build" query = Some build then
          let me = number "page" in
          connect me ~name:(page_name req)
            ?program:(List.assoc_opt "program" query)
            (number "front")
          |> Option.iter (live me (module Page))
        else (
          tell ~message:"a page from an earlier vastra serve connected: reloading it" ();
          Page.send_event ~data:"reload\n" ()));
    H.add_route_handler ~meth:`POST server
      H.Route.(exact ".vastra" @/ exact "say" @/ return)
      (fun req ->
        announce req.H.Request.body;
        H.Response.make_string (Ok ""));
    (* A page's tab came to the front, or the page went away. *)
    H.add_route_handler ~meth:`POST server
      H.Route.(exact ".vastra" @/ exact "front" @/ return)
      (fun req ->
        (match List.map int_of_string_opt (String.split_on_char '\n' req.H.Request.body) with
        | [ Some page; Some time ] ->
            let open_ =
              Mutex.protect lock (fun () ->
                  let came (p, t) = if p = page then (p, time) else (p, t) in
                  pages := List.map came !pages;
                  List.length !pages)
            in
            (* The creature glances at the tab that answers now. *)
            if open_ > 1 then tell ~pass:(Looking, 1.) ()
        | _ -> ());
        H.Response.make_string (Ok ""));
    H.add_route_handler ~meth:`POST server
      H.Route.(exact ".vastra" @/ exact "bye" @/ return)
      (fun req ->
        Option.iter
          (fun page ->
            let unmet () = not (List.mem_assoc page !pages) in
            Mutex.protect lock (fun () -> if unmet () then Hashtbl.replace gone page ());
            forget page)
          (int_of_string_opt req.H.Request.body);
        H.Response.make_string (Ok ""));
    H.add_route_handler ~meth:`POST server
      H.Route.(exact ".vastra" @/ exact "answer" @/ return)
      (fun req ->
        let body = req.H.Request.body in
        (match String.index_opt body '\n' with
        | Some i ->
            Mutex.protect lock (fun () ->
                Hashtbl.replace answers
                  (int_of_string (String.sub body 0 i))
                  (String.sub body (i + 1) (String.length body - i - 1)))
        | None -> ());
        H.Response.make_string (Ok ""));
    let status = Atomic.make `Starting in
    let thread =
      Thread.create
        (fun () ->
          match H.run ~after_init:(fun () -> Atomic.set status `Ready) server with
          | Ok () -> ()
          | Error e -> Atomic.set status (`Failed e))
        ()
    in
    let rec started () =
      match Atomic.get status with
      | `Starting ->
          Thread.delay 0.01;
          started ()
      | s -> s
    in
    match started () with
    | `Failed (Unix.Unix_error (Unix.EADDRINUSE, _, _)) ->
        prerr_endline
          (Printf.sprintf "vastra serve: port %d is in use; choose another with --port N"
             port);
        1
    | `Failed (Unix.Unix_error (e, _, _)) ->
        prerr_endline
          (Printf.sprintf "vastra serve: port %d can't be served: %s" port
             (Unix.error_message e));
        1
    | `Failed e ->
        prerr_endline
          (Diagnostic.render (Diagnostic.bug Diagnostic.nowhere (Printexc.to_string e)) "" "");
        1
    | _ ->
        ignore (Thread.create watch ());
        let url = Printf.sprintf "http://localhost:%d" port in
        address := url;
        tell ();
        let banner =
          Printf.sprintf
            "Serving %s at %s\n\
             This terminal is a REPL into the page you last looked at. Ctrl+D stops."
            folder url
        in
        let code = Repl.run ~about:banner (ask url) in
        (* Without a terminal (in the background, say), serve on after the input ends. *)
        if not (Unix.isatty Unix.stdin) then Thread.join thread;
        code
