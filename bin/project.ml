(* A project is the folder holding vastra.toml, which names the program's entries
   and where `vastra build` writes them. `vastra run` and `vastra build` take an
   entry's name where they take a file. *)
open Toml.Types

type platform = Native | Js

type entry = { name : string; file : string; on : platform list }

type t = {
  name : string;
  version : string option;
  entries : entry list;
  js_out : string;
  static : string option;
  native_out : string;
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
      only "it" [ "name"; "version"; "entries"; "js"; "native" ] top;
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
      }

(* The project in this folder, if it has a vastra.toml. *)
let here () = if Sys.file_exists file then Some (read ()) else None

let find p name =
  match List.find_opt (fun (e : entry) -> e.name = name) p.entries with
  | Some e -> e
  | None -> wrong "`%s` is not one of its entries: they are %s" name (names p.entries)

(* What a name on the command line runs or builds: a .vas file itself, or the
   file of an entry. *)
let file_of name =
  if Filename.check_suffix name ".vas" then name
  else
    match here () with
    | Some p -> (find p name).file
    | None ->
        let why = Printf.sprintf "%s is not a .vas file, and there's no %s here" in
        raise (Wrong (why name file))

(* The entries a build makes, each with where it writes: the one named, or
   every entry built on the platform. *)
let builds p name ~js =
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
