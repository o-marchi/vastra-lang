// A module beside the page, imported by page.vas and node.vas; an .mjs file,
// as npm packages often ship (vastra serve gives it its type).
export function area(w, h) { return w * h; }

// An object that holds itself, as an event holds its target: decoding reads
// only the keys its type names.
export function looped() { const o = { name: "loop" }; o.self = o; return o; }

// Something with values of its own, and a search that may give null.
export function marker(id) { return { id, at: { x: 3 }, shadow: null }; }
export function find(name) { return null; }

// Options holding a function, as a library's often do.
export function picking(options) { return options.pick(3, 9); }

// What the program that imports this set, called from here.
export function zoom(level) { zoomed(level); }

// A property its prototype gives, as a KeyboardEvent's key.
export class Key { get key() { return "k"; } }
