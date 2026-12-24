(* vastra.desktop where WebKitGTK can't be loaded, GTK there or not: `open` gives
   its error, as for any window it can't open. *)

open Vastra

let program =
  {|(ns test (:target :native) (:require [vastra.desktop :as desktop]))
(let opened @(desktop/open {:title "T" :width 3 :height 2 :page "index.html"}))
(match opened [(Err (desktop/CannotOpen _)) "can't open"] [_ "opens"])|}

let () =
  Vastra_desktop.install ();
  let s = Session.create () in
  s.run_tasks <- true;
  match Session.eval_source s program with
  | Error d ->
      prerr_endline (Diagnostic.render d program "test");
      exit 1
  | Ok outcomes -> (
      match List.rev outcomes with
      | Session.Evaluated { value = "\"can't open\""; _ } :: _ -> ()
      | _ ->
          prerr_endline "FAILED: a window opened without WebKitGTK";
          exit 1)
