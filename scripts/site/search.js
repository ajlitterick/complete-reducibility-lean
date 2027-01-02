"use strict";

// No fetch, server, third-party assets or package manager needed.
const byId = id => document.getElementById(id);
const query = byId("query"), scope = byId("scope"), more = byId("more");
const matches = byId("matches"), statusLine = byId("status");
const lower = s => s.normalize("NFC").toLowerCase();
const kind = byId("kind");
const kinds = new Map([
  ["theorem", ["theorem"]],
  ["definition", ["definition", "abbrev"]],
  ["instance", ["instance"]],
  ["type", ["class", "structure", "inductive"]]
]);
const included = new Map();
for (const [label, imports] of [["Subjects", library.topics], ["Libraries", library.libraries]]) {
  const group = document.createElement("optgroup");
  group.label = label;
  for (const [name, modules] of Object.entries(imports)) {
    included.set(name, new Set(modules));
    group.append(new Option(name + " (" + modules.length + ")", name));
  }
  scope.append(group);
}
byId("edition").textContent += "   /   " + library.toolchain;
const records = library.rows.map(row => ({
  row,
  name: lower(row.name),
  text: lower([row.name, row.module, ...(row.also || []), row.signature, row.doc].join(" "))
}));

function element(parent, tag, text, cls) {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  node.textContent = text;
  parent.append(node);
  return node;
}

function queryHash(text) {
  const params = new URLSearchParams({q: text});
  if (scope.value) params.set("scope", scope.value);
  if (kind.value) params.set("kind", kind.value);
  return "#" + params;
}

// Keep Lean code and emphasis readable without interpreting arbitrary HTML.
function docstring(card, text) {
  const p = element(card, "p", "", "doc");
  let end = 0;
  for (const m of text.matchAll(/`([^`\n]+)`|\*\*([^*\n]+)\*\*/g)) {
    p.append(text.slice(end, m.index));
    element(p, m[1] ? "code" : "strong", m[1] || m[2]);
    end = m.index + m[0].length;
  }
  p.append(text.slice(end));
}

// A subject example illustrates the import. It need not use this exact declaration.
const topics = Object.keys(library.topics).sort((a, b) => library.costs[a] - library.costs[b]);
function subjectLinks(card, r, origins) {
  const choices = topics.filter(t => origins.some(m => included.get(t).has(m)));
  if (!choices.length) return;
  const box = element(card, "details", "", "topics");
  element(box, "summary", "Available through " + choices.length +
    (choices.length === 1 ? " subject import" : " subject imports"));
  for (const topic of choices) {
    const line = element(box, "div", "", "path");
    const params = new URLSearchParams({q: r.name, scope: topic});
    element(line, "a", topic).href = "#" + params;
    element(line, "span", library.costs[topic] + " modules");
    element(line, "a", "Topic example").href = "examples/" + topic + ".html";
  }
}

function render(r) {
  const modules = included.get(scope.value);
  const origins = [r.module, ...(r.also || [])];
  const origin = modules ? origins.find(m => modules.has(m)) : r.module;
  const line = origin === r.module ? r.line : null;
  const card = element(matches, "article", "");
  const header = element(card, "div", "", "metadata");
  element(header, "span", r.kind);
  const link = element(header, "a", line ? "Source · L" + line : "Source");
  link.href = "source/" + origin + ".html" + (line ? "#L" + line : "");
  const title = element(card, "h2", "");
  const name = element(title, "a", "");
  name.href = queryHash(r.name);
  for (const part of r.name.split(".")) {
    if (name.hasChildNodes()) name.append(".", document.createElement("wbr"));
    name.append(part);
  }
  const path = element(card, "p", "", "path");
  element(path, "code", "import " + origin);
  const n = library.costs[origin];
  element(path, "span", n + (n === 1 ? " module" : " modules"));
  for (const m of origins) {
    if (m === origin) continue;
    element(card, "a", "Also in " + m, "metadata").href = "source/" + m + ".html";
  }
  subjectLinks(card, r, origins);
  if (r.doc) docstring(card, r.doc.trim());
  element(card, "pre", r.signature);
}

let results = [], count = 0;
function showMore() {
  const end = Math.min(count + 20, results.length);
  while (count < end) render(results[count++].row);
  more.hidden = count === results.length;
  statusLine.textContent = count === 0
    ? "No matches. Try fewer words or clear the import and kind filters."
    : "Showing " + count.toLocaleString() + " of " + results.length.toLocaleString() +
      " matching declarations";
}

function search() {
  const spelling = query.value.trim().normalize("NFC");
  const q = lower(spelling);
  const words = q.split(/\s+/);
  const modules = included.get(scope.value);
  const accepted = kinds.get(kind.value);
  const example = byId("example");
  example.hidden = !topics.includes(scope.value);
  if (!example.hidden) {
    example.textContent = "Worked example for " + scope.value;
    example.href = "examples/" + scope.value + ".html";
  } else {
    example.removeAttribute("href");
  }
  results = [];
  for (const r of records) {
    if (accepted && !accepted.includes(r.row.kind)) continue;
    if (modules && !modules.has(r.row.module) && !r.row.also?.some(m => modules.has(m))) continue;
    if (!words.every(w => r.text.includes(w))) continue;
    // Lean distinguishes IsRational from isRational. Prefer the typed
    // spelling, while still accepting case-insensitive matches.
    const score = !q ? (r.row.doc && r.row.line ? 0 : 1) :
      r.row.name === spelling ? 0 : r.name === q ? 1 :
      r.row.name.endsWith("." + spelling) ? 2 : r.name.endsWith("." + q) ? 3 :
      words.every(w => r.name.includes(w)) ? 4 : 5;
    results.push({row: r.row, score});
  }
  results.sort((a, b) => a.score - b.score || a.row.name.length - b.row.name.length);
  matches.replaceChildren();
  count = 0;
  showMore();
}

function restore() {
  clearTimeout(timer);
  const params = new URLSearchParams(location.hash.slice(1));
  query.value = params.get("q") || "";
  const topic = params.get("scope");
  scope.value = included.has(topic) ? topic : "";
  const family = params.get("kind");
  kind.value = kinds.has(family) ? family : "";
  search();
}

function update() {
  clearTimeout(timer);
  const hash = queryHash(query.value);
  // Use a fragment so file:// works too. onhashchange renders the new results.
  if (location.hash !== hash) location.replace(hash);
  else search();
}

let timer;
query.oninput = () => {
  clearTimeout(timer);
  timer = setTimeout(update, 150);
};
scope.onchange = update;
kind.onchange = update;
byId("search").onsubmit = event => { event.preventDefault(); update(); };
more.onclick = showMore;
window.onhashchange = restore;
restore();
