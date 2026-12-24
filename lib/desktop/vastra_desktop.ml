(* vastra.desktop: a page in a window of its own, through WebKitGTK on Linux,
   whose C functions ctypes finds as the program runs, so building needs no
   headers. The window's events run between the program's timers. *)

open Ctypes
open Vastra
open Value

let wrong () = raise (Internal "vastra.desktop")

(* Loaded the first time a window opens: a program that opens none never needs
   the libraries. *)
let library name = lazy (Dl.dlopen ~filename:name ~flags:[ Dl.RTLD_NOW; Dl.RTLD_GLOBAL ])
let gtk = library "libgtk-3.so.0"
let webkit = library "libwebkit2gtk-4.1.so.0"
let c lib name typ = lazy (Foreign.foreign ~from:(Lazy.force lib) name typ)
let widget = ptr void
let init = c gtk "gtk_init_check" (ptr void @-> ptr void @-> returning bool)
let window_new = c gtk "gtk_window_new" (int @-> returning widget)
let set_title = c gtk "gtk_window_set_title" (widget @-> string @-> returning void)

let set_size =
  c gtk "gtk_window_set_default_size" (widget @-> int @-> int @-> returning void)

let add = c gtk "gtk_container_add" (widget @-> widget @-> returning void)
let show_all = c gtk "gtk_widget_show_all" (widget @-> returning void)
let destroy = c gtk "gtk_widget_destroy" (widget @-> returning void)
let pending = c gtk "gtk_events_pending" (void @-> returning bool)
let iterate = c gtk "gtk_main_iteration_do" (bool @-> returning bool)
let view_new = c webkit "webkit_web_view_new" (void @-> returning widget)
let load = c webkit "webkit_web_view_load_uri" (widget @-> string @-> returning void)
let handler = widget @-> ptr void @-> returning void

let connect =
  c gtk "g_signal_connect_data"
    (widget @-> string @-> Foreign.funptr handler @-> ptr void @-> ptr void @-> int
   @-> returning ulong)

(* The callbacks C holds: kept here, so the collector never frees one. *)
let held = ref []

let on w signal f =
  held := f :: !held;
  ignore (Lazy.force connect w signal f null null 0)

(* A page beside the program, or a URL. *)
let address page =
  if String.contains page ':' && Util.contains page "://" then page
  else
    let path =
      if Filename.is_relative page then Filename.concat (Sys.getcwd ()) page else page
    in
    "file://" ^ path

(* Opens the window, and waits until it is closed: by the person, or by the
   page's window.close(). *)
let open_ = function
  | [ Record config ] ->
      Task
        (fun k ->
          let field key = Value.field key config in
          let text key = match field key with Str s -> s | _ -> wrong () in
          let size key =
            match field key with Int n -> max 1 (Builtins.small n) | _ -> wrong ()
          in
          let cannot why =
            k (Builtins.err (Ctor ("vastra.desktop/CannotOpen", [ Str why ])))
          in
          match
            ignore (Lazy.force webkit);
            Lazy.force init null null
          with
          | exception Dl.DL_error why -> cannot why
          | false -> cannot "no display to open it on"
          | true ->
              let w = Lazy.force window_new 0 and view = Lazy.force view_new () in
              let closed = ref false in
              Lazy.force set_title w (text "title");
              Lazy.force set_size w (size "width") (size "height");
              Lazy.force add w view;
              on w "destroy" (fun _ _ -> closed := true);
              on view "close" (fun _ _ -> Lazy.force destroy w);
              Lazy.force load view (address (text "page"));
              Lazy.force show_all w;
              let finished () =
                while Lazy.force pending () do
                  ignore (Lazy.force iterate false)
                done;
                if !closed then Some (Builtins.ok Unit) else None
              in
              wait (Builtins.poll finished) k)
  | _ -> wrong ()

(* Provides vastra.desktop's natives, beside the platform's others. *)
let install () =
  Builtins.extra :=
    !Builtins.extra
    @ [ ("vastra.desktop/open", Builtin { builtin_name = "open"; run = open_ }) ]
