#!/usr/bin/env python3
"""Build an offline declaration browser from Lean's .lake/declarations.jsonl."""
from collections import defaultdict
from html import escape
import json
from pathlib import Path
import re
import shutil
import sys

from check_layers import TOPICS, TOPS, closure, imports, read_graph, source

OUT = Path(".lake/api")
ASSETS = ("index.html", "style.css", "search.js")


def check_output(graph):
    # A directory left over from an older build can contain unrelated files.
    # Refuse to package or silently delete them.
    if OUT.is_symlink() or (OUT.exists() and not OUT.is_dir()):
        sys.exit(f"Expected a directory at {OUT}")
    files = {OUT / name for name in (*ASSETS, "LICENSE.txt", "modules.html", "data.js")}
    files.update(OUT / "source" / (m + ".html") for m in graph)
    for topic in TOPICS:
        files.update(OUT / "examples" / (topic + ext) for ext in (".html", ".lean"))
    dirs = {OUT / "source", OUT / "examples"}
    for p in OUT.rglob("*"):
        if p.is_symlink() or (p.is_dir() and p not in dirs) or (not p.is_dir() and p not in files):
            sys.exit(f"Unexpected entry {p}. Move {OUT} aside and rebuild.")


def read_index(graph):
    rows, extra = {}, defaultdict(list)
    modules = None
    with Path(".lake/declarations.jsonl").open(encoding="utf-8") as index:
        for line in index:
            r = json.loads(line)
            if modules is not None:
                sys.exit("Unexpected data after end of index")
            if "modules" in r:
                modules = r["modules"]
                continue
            if r["module"] not in graph:
                sys.exit(f"Unknown module {r['module']}")
            if "shared" in r:
                extra[r["shared"]].append(r["module"])
                continue
            name = r["name"]
            if name in rows or not r["signature"]:
                sys.exit(f"Invalid or duplicate declaration {name}")
            rows[name] = r
    if not modules or sorted(modules) != sorted(graph) or not rows:
        sys.exit("Incomplete index. Run lake env lean -j1 -DElab.async=false scripts/DeclarationIndex.lean")
    for name, others in extra.items():
        if name not in rows or rows[name]["module"] in others or len(set(others)) != len(others):
            sys.exit(f"Invalid shared declaration {name}")
        rows[name]["also"] = sorted(others)
    return [rows[k] for k in sorted(rows)]


def head(title, css):
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width">
<title>{escape(title)}</title><link rel="stylesheet" href="{css}style.css"></head>
"""


def relations(caption, modules):
    if not modules:
        return ""
    links = "".join(f'<li><a href="{m}.html">{m}</a></li>' for m in sorted(modules))
    return f'<details><summary>{caption} ({len(modules)})</summary><ul>{links}</ul></details>'


def write_source(module, text, imports, users):
    # Use only the named library files, never a copy of the checkout.
    lines = text.splitlines()
    link = "scope" if module in TOPICS or module in TOPS else "q"
    with (OUT / "source" / (module + ".html")).open("w", encoding="utf-8") as page:
        page.write(head(module, "../"))
        page.write(f"""<body class="source"><header>
<nav><a href="../index.html#{link}={module}">Search declarations</a> ·
<a href="../modules.html#{module}">Module index</a></nav>
<code>import {module}</code>
{relations("Project imports", imports)}{relations("Imported directly by", users)}
</header><pre>""")
        write_lines(page, lines)
    return len(lines)


def write_lines(page, lines):
    for i, line in enumerate(lines, 1):
        page.write(f'<span id="L{i}"><a href="#L{i}">{i}</a>{escape(line)}</span>\n')
    page.write("</pre></body></html>\n")


def write_example(topic):
    name = topic.rpartition(".")[2]
    path = Path("examples/Examples") / (name + ".lean")
    if path.is_symlink() or imports(path) != [topic]:
        sys.exit(f"Expected a single import of {topic} in {path}")
    folder = OUT / "examples"
    folder.mkdir(exist_ok=True)
    shutil.copyfile(path, folder / (topic + ".lean"))
    with (folder / (topic + ".html")).open("w", encoding="utf-8") as page:
        page.write(head(f"Worked example · {topic}", "../"))
        page.write(f"""<body class="source"><header>
<nav><a href="../index.html#scope={topic}">Search this import</a> ·
<a href="../modules.html#{topic}">Module index</a></nav>
<code>import {topic}</code>
<a href="{topic}.lean" download="First.lean">Download as First.lean</a>
</header><pre>""")
        write_lines(page, path.read_text(encoding="utf-8").splitlines())


def write_directory(titles, costs):
    with (OUT / "modules.html").open("w", encoding="utf-8") as page:
        page.write(head("Module index", ""))
        page.write("""<body><main class="directory">
<header><a href="index.html">Search declarations</a><h1>Module index</h1>
<p>Open a file to see its direct imports and which modules import it.
Counts include the file and all its project dependencies.</p><nav>""")
        page.write(" · ".join(f'<a href="#{t}">{t}</a>' for t in ("Subjects", *TOPS)))
        page.write("</nav></header>")
        for title in ("Subjects", *TOPS):
            if title == "Subjects":
                names = TOPICS
            else:
                names = [m for m in sorted(titles) if m.split(".")[0] == title and m not in TOPICS]
            page.write(f'<h2 id="{title}">{title}</h2><dl>')
            for m in names:
                anchor = f' id="{m}"' if m != title else ""
                search = (f' · <a href="index.html#scope={m}">Search this import</a>'
                          if m in TOPICS or m in TOPS else "")
                if m in TOPICS:
                    search += f' · <a href="examples/{m}.html">Worked example</a>'
                page.write(f'<dt{anchor}><a href="source/{m}.html">{m}</a> ({costs[m]}){search}</dt>'
                           f'<dd>{escape(titles[m])}</dd>\n')
            page.write("</dl>")
        page.write("</main></body></html>\n")


def main():
    graph = read_graph()
    rows = read_index(graph)
    check_output(graph)
    (OUT / "source").mkdir(parents=True, exist_ok=True)
    for asset in ASSETS:
        shutil.copyfile(Path("scripts/site") / asset, OUT / asset)
    shutil.copyfile("LICENSE", OUT / "LICENSE.txt")

    uses = {m: [dep for dep in deps if dep in graph] for m, deps in graph.items()}
    users = defaultdict(list)
    for name, deps in uses.items():
        for dep in deps:
            users[dep].append(name)
    lengths, titles = {}, {}
    for m in graph:
        text = source(m).read_text(encoding="utf-8")
        heading = re.search(r"^/-!\s*# (.+)$", text, re.M)
        titles[m] = heading[1].replace("-/", "").strip() if heading else "Library import"
        lengths[m] = write_source(m, text, uses[m], users[m])
    for r in rows:
        if r["line"] is not None and not 1 <= r["line"] <= lengths[r["module"]]:
            sys.exit(f"Invalid source range for {r['name']}. Rebuild the library and index.")
    costs = {m: len(closure(graph, m)) for m in graph}
    for topic in TOPICS:
        write_example(topic)
    write_directory(titles, costs)
    payload = {
        "toolchain": Path("lean-toolchain").read_text().strip(),
        "topics": {m: sorted(closure(graph, m)) for m in TOPICS},
        "libraries": {m: sorted(closure(graph, m)) for m in TOPS},
        "costs": costs,
        "rows": rows,
    }
    data = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    (OUT / "data.js").write_text("const library = " + data + ";\n", encoding="utf-8")
    print(f"{len(rows)} public names, {len(lengths)} modules. Open {OUT / 'index.html'}")


if __name__ == "__main__":
    main()
