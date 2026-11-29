// What vastra serve adds to a page's printed program: it keeps the page in
// touch with serve. A save of the program that checks sends the code that runs
// what changed, which runs here, where it reaches the program's names; a save
// the running page can't take, such as a change of type, reloads it, as does a
// save of its other files. A save that doesn't check is told in serve's
// terminal; the page keeps running the version that did.
function serve(build, files) {
  let me = "";
  const events = new EventSource("/.vastra/live?build=" + build + "&front=0");
  events.onmessage = (event) => {
    const [kind, about, ...rest] = event.data.split("\n");
    if (kind === "page") me = about;
    else if (kind === "code" && about === files[0]) eval(rest.join("\n"));
    else if (kind === "reload" || (kind === "vas" && files.includes(about))) location.reload();
    else if (kind === "repl") refuse(about);
  };
  // Gone at once, rather than when serve's next ping fails.
  addEventListener("pagehide", () => navigator.sendBeacon("/.vastra/bye", me));
}

// The REPL reaches a page that runs printed code in a later version: until
// then, its answer says so, rather than leaving the REPL waiting.
function refuse(id) {
  const why = JSON.stringify("this page runs printed code, which the REPL doesn't reach yet");
  fetch("/.vastra/answer", { method: "POST", body: id + "\nproblem \"\" " + why + " 0 0 \"\" " + why });
}

// A module the program imports, found as vastra.js finds it: beside the page,
// or a package in the node_modules there, by the package's package.json.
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
