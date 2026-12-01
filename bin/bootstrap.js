// What vastra serve adds to a page's printed program: it keeps the page in
// touch with serve. A save of the program that checks sends the code that runs
// what changed, which runs here, where it reaches the program's names; a save
// the running page can't take, such as a change of type, reloads it, as does a
// save of its other files. A save that doesn't check is told in serve's
// terminal; the page keeps running the version that did. What is typed at
// serve's prompt runs here too, printed.
function serve(build, files) {
  let me = "";
  // When this tab last came to the front, kept across reloads: serve's REPL
  // talks to the page that came to the front last.
  let front = "0";
  try {
    front = sessionStorage.getItem("vastra-front") ?? "0";
  } catch (_) {}
  const cameToFront = () => {
    front = String(Date.now());
    try {
      sessionStorage.setItem("vastra-front", front);
    } catch (_) {}
    if (me !== "") fetch("/.vastra/front", { method: "POST", body: me + "\n" + front });
  };
  if (document.hasFocus()) cameToFront();
  addEventListener("focus", cameToFront);
  document.addEventListener("visibilitychange", () => {
    if (document.visibilityState === "visible") cameToFront();
  });
  const query = "?build=" + build + "&front=" + front + "&program=" + encodeURIComponent(files[0]);
  const events = new EventSource("/.vastra/live" + query);
  events.onmessage = (event) => {
    const [kind, about, ...rest] = event.data.split("\n");
    if (kind === "page") me = about;
    else if (kind === "code" && about === files[0]) eval(rest.join("\n"));
    else if (kind === "run") answer(about, rest.join("\n"));
    else if (kind === "reload" || (kind === "vas" && files.includes(about))) location.reload();
  };
  // Gone at once, rather than when serve's next ping fails.
  addEventListener("pagehide", () => navigator.sendBeacon("/.vastra/bye", me));
}

// What was typed at serve's prompt, printed, which runs here, where it reaches
// the program's names. What it printed, and what it showed for each expression
// or why its task failed, go back to serve.
function answer(id, code) {
  const printed = [];
  const log = console.log;
  console.log = (...xs) => {
    printed.push(xs.join(" "));
    log(...xs);
  };
  const told = (parts) => {
    console.log = log;
    const output = printed.length > 0 ? ["output " + ocaml(printed.join("\n"))] : [];
    fetch("/.vastra/answer", { method: "POST", body: id + "\n" + output.concat(parts).join("\n") });
  };
  const problem = (p) => {
    const fields = [ocaml(p.label), ocaml(p.message), p.start, p.stop];
    fields.push(ocaml(p.notes), ocaml(p.text));
    told(["problem " + fields.join(" ")]);
  };
  const plain = (x) =>
    ({ label: "", message: String(x), start: 0, stop: 0, notes: "", text: String(x) });
  const fault = (x) => problem(x?.problem ?? plain(x));
  const shown = (v) => (typeof v === "string" ? "evaluated " + ocaml(v) + ' ""' : "failed " + ocaml(v.failed));
  try {
    vastra.reply(eval(code), (ok, v) => (ok ? told(v.map(shown)) : fault(v)));
  } catch (x) {
    fault(x);
  }
}

// A string as OCaml writes one, which serve reads.
function ocaml(s) {
  const escaped = { "\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t" };
  const each = (c) => escaped[c] ?? "\\" + String(c.charCodeAt(0)).padStart(3, "0");
  return '"' + s.replace(/[\\"\x00-\x1f]/g, each) + '"';
}

// A module the program imports, found beside the page, or a package in the
// node_modules there, by the package's package.json.
async function serveImport(spec) {
  let url = spec;
  if (!/^[./]|:/.test(spec)) {
    const parts = spec.split("/");
    const name = spec.startsWith("@") ? parts.slice(0, 2).join("/") : parts[0];
    url = "node_modules/" + spec;
    if (name === spec) url += "/" + entry(await (await fetch(url + "/package.json")).text());
  }
  return import(new URL(url, document.baseURI).href);
}

function entry(manifest) {
  let p;
  try {
    p = JSON.parse(manifest);
  } catch (_) {
    return "index.js";
  }
  let e = p.exports;
  if (e && typeof e === "object" && "." in e) e = e["."];
  while (e && typeof e === "object") e = e.browser || e.import || e.default;
  return typeof e === "string" ? e : p.module || p.main || "index.js";
}
