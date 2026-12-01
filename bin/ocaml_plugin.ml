(* The interpreter's way into a program's own natives: the call compiled into a
   plugin by ocamlfind, against the installed vastra library, and loaded. A
   native build calls it directly instead (Compile). *)

open Vastra

let p = Printf.sprintf
let plugins = ref 0

(* A package's code, and that of the packages it needs, loaded once: each one's
   .cmxs beside its archive. One the vastra command has already is skipped. *)
let loaded_packages = Hashtbl.create 8

let load_packages packages =
  if packages <> [] then
    let archives =
      Unix.open_process_args_in "ocamlfind"
        (Array.of_list
           ([ "ocamlfind"; "query"; "-r"; "-predicates"; "native"; "-format"; "%d/%a" ]
           @ packages))
      |> In_channel.input_lines
    in
    List.iter
      (fun archive ->
        let plugin = Filename.remove_extension archive ^ ".cmxs" in
        if Sys.file_exists plugin && not (Hashtbl.mem loaded_packages plugin) then (
          Hashtbl.replace loaded_packages plugin ();
          try Dynlink.loadfile plugin with Dynlink.Error (Module_already_loaded _) -> ()))
      archives

let load ~(name : Ast.binding) ~path ~packages ty =
  let fail ?(notes = []) message =
    Diagnostic.fail
      (List.fold_left
         (fun d n -> Diagnostic.note n d)
         (Diagnostic.make Type name.name_span message)
         notes)
  in
  match Ocaml_calls.signature ty with
  | None -> fail "a type that cannot cross to OCaml"
  | Some signature ->
      let dir = Filename.temp_dir "vastra-ocaml" "" in
      (* Each plugin a module of its own name: Dynlink loads a name once. *)
      incr plugins;
      let file = p "vastra_ocaml_%d" !plugins in
      let source = Filename.concat dir (file ^ ".ml")
      and plugin = Filename.concat dir (file ^ ".cmxs") in
      Out_channel.with_open_text source (fun oc ->
          output_string oc
            (p "open Vastra\nlet () = Ocaml_calls.loaded := Some %s\n"
               (Ocaml_calls.value name.name path signature)));
      let q = Filename.quote in
      let command =
        p "ocamlfind ocamlopt -shared -package %s %s -o %s 2> %s"
          (String.concat "," ("vastra" :: packages))
          (q source) (q plugin)
          (q (Filename.concat dir "errors"))
      in
      let status = Sys.command command in
      if status = 127 then
        fail
          ~notes:[ "OCaml's tools come with opam: eval $(opam env)" ]
          "an OCaml call needs ocamlfind, which is not on the PATH"
      else if status <> 0 then
        (* OCaml's own words, after its location. *)
        let errors =
          In_channel.with_open_text (Filename.concat dir "errors") In_channel.input_all
        in
        let said =
          match Str.bounded_split (Str.regexp_string "Error: ") errors 2 with
          | [ _; said ] | [ said ] -> String.trim said
          | _ -> ""
        in
        fail ~notes:[ said ] (p "%s is not an OCaml value of this type" path)
      else (
        load_packages packages;
        Dynlink.loadfile plugin;
        match !Ocaml_calls.loaded with
        | Some v ->
            Ocaml_calls.loaded := None;
            v
        | None -> fail (p "%s gave no value" path))

let install () = Ocaml_calls.load := load
