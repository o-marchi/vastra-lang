(* A project is the folder holding vastra.toml, which names the program's entries,
   where `vastra build` writes them, and what the program uses from outside.
   `vastra run` and `vastra build` take an entry's name where they take a file. *)
open Toml.Types
open Vastra

type platform = Native | Js

type entry = { name : string; file : string; on : platform list }

(* Where a dependency comes from says which platform uses it. *)
type dependency =
  | Opam of string * string  (* the package and its version *)
  | Npm of string * string
  | System of string * string  (* a name, and the library file the program opens *)

type t = {
  name : string;
  version : string option;
  entries : entry list;
  js_out : string;
  static : string option;
  native_out : string;
  dependencies : dependency list;
}

let file = "vastra.toml"

exception Wrong of string

let wrong fmt = Printf.ksprintf (fun s -> raise (Wrong (file ^ ": " ^ s))) fmt
let get table key = Table.find_opt (Table.Key.of_string key) table
let names entries = String.concat ", " (List.map (fun (e : entry) -> e.name) entries)

(* A key nothing reads is a mistake, as a misspelt [entires] would be. *)
let only where keys table =
  Table.iter
    (fun key _ ->
      let key = Table.Key.to_string key in
      if not (List.mem key keys) then
        wrong "%s has no key `%s`: its keys are %s" where key (String.concat ", " keys))
    table

let text where table key =
  match get table key with
  | None -> None
  | Some (TString s) -> Some s
  | Some _ -> wrong "`%s` in %s is text, in quotes" key where

let section table key =
  match get table key with
  | None -> Table.empty
  | Some (TTable t) -> t
  | Some _ -> wrong "`%s` is a section, written [%s]" key key

let entry (key, value) =
  let name = Table.Key.to_string key in
  let where = "the entry " ^ name in
  match value with
  | TString file -> { name; file; on = [ Native; Js ] }
  | TTable t ->
      only where [ "file"; "on" ] t;
      let on =
        match text where t "on" with
        | None -> [ Native; Js ]
        | Some "native" -> [ Native ]
        | Some "js" -> [ Js ]
        | Some s -> wrong "%s is built `on` \"native\" or \"js\", not %S" where s
      in
      (match text where t "file" with
      | Some file -> { name; file; on }
      | None -> wrong "%s needs its `file`" where)
  | _ -> wrong "%s is a file, as in %s = \"%s.vas\"" where name name

let dependency (key, value) =
  let name = Table.Key.to_string key in
  let where = "the dependency " ^ name in
  let from = function TTable t -> Table.bindings t | _ -> [] in
  match List.map (fun (k, v) -> (Table.Key.to_string k, v)) (from value) with
  | [ ("opam", TString version) ] -> Opam (name, version)
  | [ ("npm", TString version) ] -> Npm (name, version)
  | [ ("system", TString library) ] -> System (name, library)
  | ("git", _) :: _ -> wrong "%s comes from git, which vastra doesn't fetch yet" where
  | _ ->
      wrong "%s says where it comes from, opam, npm or system: %s = { opam = %S }"
        where name "1.0.0"

let read () =
  match Toml.Parser.from_filename file with
  | `Error (message, at) ->
      (* The parser's message starts by saying where, as the line already does. *)
      let message =
        match String.index_opt message ')' with
        | Some i when String.starts_with ~prefix:"Error in " message ->
            String.sub message (i + 3) (String.length message - i - 3)
        | _ -> message
      in
      raise (Wrong (Printf.sprintf "%s:%d:%d: %s" file at.line at.column message))
  | `Ok top ->
      only "it" [ "name"; "version"; "entries"; "js"; "native"; "dependencies" ] top;
      let js = section top "js" and native = section top "native" in
      only "[js]" [ "out"; "static" ] js;
      only "[native]" [ "out" ] native;
      {
        name =
          (match text "it" top "name" with
          | Some name -> name
          | None -> wrong "it needs the project's `name`, as in name = \"game\"");
        version = text "it" top "version";
        entries = List.map entry (Table.bindings (section top "entries"));
        js_out = Option.value (text "[js]" js "out") ~default:"out/js";
        static = text "[js]" js "static";
        native_out = Option.value (text "[native]" native "out") ~default:"out/native";
        dependencies = List.map dependency (Table.bindings (section top "dependencies"));
      }

(* The project in this folder, if it has a vastra.toml. *)
let here () = if Sys.file_exists file then Some (read ()) else None

let find p name =
  match List.find_opt (fun (e : entry) -> e.name = name) p.entries with
  | Some e -> e
  | None -> wrong "`%s` is not one of its entries: they are %s" name (names p.entries)

(* The first line a command prints, trimmed, or "" when it fails. *)
let first_line command =
  let out = Unix.open_process_in (command ^ " 2>/dev/null") in
  let line = try String.trim (input_line out) with End_of_file -> "" in
  if Unix.close_process_in out = WEXITED 0 then line else ""

let opens library =
  match Dl.dlopen ~filename:library ~flags:[ Dl.RTLD_LAZY ] with
  | handle -> Dl.dlclose ~handle; true
  | exception Dl.DL_error _ -> false

(* The version of the npm package in node_modules beside vastra.toml. *)
let npm_version name =
  let path = Filename.concat (Filename.concat "node_modules" name) "package.json" in
  match Json.parse (In_channel.with_open_bin path In_channel.input_all) with
  | Ctor ("Ok", [ Ctor ("vastra.json/JObject", [ Vector fields ]) ]) -> (
      match List.assoc_opt "version" (Array.to_list (Json.by_key fields)) with
      | Some (Ctor ("vastra.json/JString", [ Str v ])) -> v
      | _ -> "")
  | _ | (exception Sys_error _) -> ""

(* The versions installed in the opam switch a native build links against: the one
   whose ocamlfind is on the path, a folder's own (_opam) or one by its name. *)
let opam_versions names =
  let prefix = Filename.dirname (first_line "ocamlfind printconf destdir") in
  let switch =
    if Filename.basename prefix = "_opam" then Filename.dirname prefix
    else Filename.basename prefix
  in
  let switch = "--switch=" ^ Filename.quote switch in
  let list = "opam list --installed --short --columns=name,version" in
  let command = list :: switch :: names in
  let out = Unix.open_process_in (String.concat " " command ^ " 2>/dev/null") in
  let lines = In_channel.input_lines out in
  ignore (Unix.close_process_in out);
  List.filter_map
    (fun line ->
      match List.filter (( <> ) "") (String.split_on_char ' ' line) with
      | [ name; version ] -> Some (name, version)
      | _ -> None)
    lines

(* Before a build or a run starts, what its platform's dependencies need is here,
   or it stops saying what to install. *)
let check p ~js =
  let opam_names = function Opam (name, _) -> Some name | _ -> None in
  let opam = List.filter_map opam_names p.dependencies in
  let installed = if js || opam = [] then [] else opam_versions opam in
  let differs what name wanted found how =
    if found = "" then wrong "the %s %s %s isn't installed\n  %s" what name wanted how
    else if found <> wanted then
      wrong "it asks for the %s %s %s, and %s is installed" what name wanted found
  in
  List.iter
    (function
      | Npm (name, version) when js ->
          differs "npm package" name version (npm_version name)
            (Printf.sprintf "npm install %s@%s" name version)
      | Opam (name, version) when not js ->
          let found = Option.value (List.assoc_opt name installed) ~default:"" in
          differs "OCaml package" name version found
            (Printf.sprintf "opam install %s.%s" name version)
      | System (name, library) when not js && not (opens library) ->
          let package = first_line ("opam show --field=depexts conf-" ^ name) in
          wrong "the program opens %s (%s), which isn't installed%s" library name
            (if package = "" then "" else "\n  your system's package for it: " ^ package)
      | _ -> ())
    p.dependencies

(* What a name on the command line runs or builds: a .vas file itself, or the
   file of an entry, once the platform's dependencies are checked. *)
let file_of name ~js =
  if Filename.check_suffix name ".vas" then name
  else
    match here () with
    | Some p ->
        let e = find p name in
        check p ~js;
        e.file
    | None ->
        let why = Printf.sprintf "%s is not a .vas file, and there's no %s here" in
        raise (Wrong (why name file))

(* The entries a build makes, each with where it writes: the one named, or
   every entry built on the platform. *)
let builds p name ~js =
  check p ~js;
  let platform = if js then Js else Native in
  let where = if js then "JavaScript" else "native" in
  let out (e : entry) =
    if js then Filename.concat p.js_out (e.name ^ ".js")
    else Filename.concat p.native_out e.name
  in
  match name with
  | Some name ->
      let e = find p name in
      if List.mem platform e.on then [ (e, out e) ]
      else wrong "the entry %s isn't built for %s: its `on` leaves it out" name where
  | None -> (
      match List.filter (fun (e : entry) -> List.mem platform e.on) p.entries with
      | [] -> wrong "none of its entries is built for %s" where
      | es -> List.map (fun e -> (e, out e)) es)

let shell command = if Sys.command command <> 0 then wrong "`%s` failed" command

let make_dir dir = shell ("mkdir -p " ^ Filename.quote dir)

(* A page's own files, its HTML among them, go beside its built programs. *)
let copy_static p =
  Option.iter
    (fun dir ->
      if not (Sys.file_exists dir && Sys.is_directory dir) then
        wrong "[js] static names %s, which isn't a folder here" dir;
      make_dir p.js_out;
      let q = Filename.quote in
      shell (Printf.sprintf "cp -RL %s/. %s" (q dir) (q p.js_out)))
    p.static
