(* Where a module that a page loads finds what it imports. A browser follows only
   addresses, so vastra serve finds a package by its name, in the node_modules
   nearest the module, as Node and bundlers do. *)

open Vastra

(* An import may leave out the end of a file's name, as bundlers allow. *)
let file path =
  let is_file f = Sys.file_exists f && not (Sys.is_directory f) in
  List.find_opt is_file [ path; path ^ ".js"; path ^ ".mjs"; path ^ "/index.js" ]

let keys = function
  | Value.Ctor ("vastra.json/JObject", [ Vector held ]) ->
      Array.to_list (Json.by_key held)
  | _ -> []

let manifest folder =
  match In_channel.with_open_bin (folder ^ "/package.json") In_channel.input_all with
  | text -> ( match Json.parse text with Ctor ("Ok", [ j ]) -> keys j | _ -> [])
  | exception Sys_error _ -> []

(* What an export gives a page: the first that fits, where it names conditions. *)
let rec for_page = function
  | Value.Ctor ("vastra.json/JString", [ Str file ]) -> Some file
  | Ctor ("vastra.json/JArray", [ Vector choices ]) ->
      List.find_map for_page (Array.to_list choices)
  | export ->
      let fits (k, _) = List.mem k [ "browser"; "import"; "module"; "default" ] in
      List.find_map (fun (_, v) -> for_page v) (List.filter fits (keys export))

(* The export for [part], . or ./part of a package. One written ./parts/* is for any
   part there, and puts its name where the file's has a *. *)
let exported exports part =
  let matching (key, export) =
    match String.split_on_char '*' key with
    | [ key ] when key = part -> for_page export
    | [ before; after ]
      when String.starts_with ~prefix:before part
           && String.ends_with ~suffix:after part
           && String.length part >= String.length before + String.length after ->
        let from = String.length before in
        let name =
          String.sub part from (String.length part - from - String.length after)
        in
        let put file = String.concat name (String.split_on_char '*' file) in
        Option.map put (for_page export)
    | _ -> None
  in
  match keys exports with
  | (k, _) :: _ as parts when String.starts_with ~prefix:"." k ->
      List.find_map matching parts
  | _ -> if part = "." then for_page exports else None

(* The file of [part] of the package in [folder]. *)
let within folder part =
  let main folder =
    let held = manifest folder in
    let named k = Option.bind (List.assoc_opt k held) for_page in
    let names = List.filter_map named [ "browser"; "module"; "main" ] in
    List.find_map (fun f -> file (folder ^ "/" ^ f)) (names @ [ "index.js" ])
  in
  match List.assoc_opt "exports" (manifest folder) with
  | Some exports -> Option.bind (exported exports part) (fun f -> file (folder ^ "/" ^ f))
  | None when part = "." -> main folder
  | None -> (
      let path = folder ^ "/" ^ part in
      match file path with Some f -> Some f | None -> main path)

(* The file a module in [folder] imports as [spec], up to the folder [root]. *)
let rec find ~root folder spec =
  match String.split_on_char '/' spec with
  | ("." | "..") :: _ -> file (folder ^ "/" ^ spec)
  | first :: rest ->
      let scoped = String.starts_with ~prefix:"@" first && rest <> [] in
      let name = if scoped then first ^ "/" ^ List.hd rest else first in
      let part = if scoped then List.tl rest else rest in
      let package = folder ^ "/node_modules/" ^ name in
      if first = "" || String.contains first ':' then None
      else if Sys.file_exists package then
        within package (String.concat "/" ("." :: part))
      else if String.length folder <= String.length root then None
      else find ~root (Filename.dirname folder) spec
  | [] -> None

(* The address of what a module in [folder] imports as [spec]; one that isn't found
   stays as written, for the browser to refuse. Named by its real file, so that a
   package that two others import is loaded once. *)
let address ~root folder spec =
  match Option.map Unix.realpath (find ~root folder spec) with
  | Some f when String.starts_with ~prefix:(root ^ "/") f ->
      let n = String.length root in
      let skip c = c = '/' || c = '@' in
      Tiny_httpd.Util.percent_encode ~skip (String.sub f n (String.length f - n))
  | _ -> spec

(* from "manners", import "manners" and import("manners"). *)
let importing =
  let blank = "[ \t\r\n]*" in
  Str.regexp
    (Printf.sprintf {|\(\bfrom%s\|\bimport%s(?%s\)\(["']\)\([^"']+\)\2|}
       blank blank blank)

(* The text of the module in [file], with addresses for what it imports. *)
let addressed ~root file text =
  let found text =
    let part n = Str.matched_group n text in
    let before = part 1 and quote = part 2 and spec = part 3 in
    before ^ quote ^ address ~root (Filename.dirname file) spec ^ quote
  in
  Str.global_substitute importing found text
