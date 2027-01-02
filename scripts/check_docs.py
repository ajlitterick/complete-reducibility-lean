#!/usr/bin/env python3
"""Check local links, source anchors and the one-import downstream examples."""
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote, urlsplit

from check_layers import TOPICS, imports, source
from start_project import GUIDE, starter_files


@lru_cache(None)
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


@lru_cache(None)
def headings(path):
    # Headings in the guides are plain Markdown with unique titles.
    return {re.sub(r"[^\w -]", "", line.lstrip("# ").strip().lower()).replace(" ", "-")
            for line in lines(path) if line.startswith("#")}


def check_link(page, url, label):
    u = urlsplit(url)
    if u.scheme == "https" and u.netloc:
        return
    if u.scheme or u.netloc or u.path.startswith("/"):
        return "expected a relative path or HTTPS link"
    p = (page.parent / unquote(u.path)).resolve() if u.path else page.resolve()
    if not p.is_relative_to(Path.cwd()) or not p.exists():
        return "missing file"
    fragment = unquote(u.fragment)
    if not fragment:
        return
    if p.suffix == ".md":
        if fragment not in headings(p):
            return "missing heading"
        return
    match = re.fullmatch(r"L(\d+)", fragment)
    if p.suffix != ".lean" or not match:
        return "unknown fragment"
    i = int(match[1])
    if not 1 <= i <= len(lines(p)):
        return "line out of range"
    text = lines(p)[i-1].strip()
    if not re.match(r"(theorem|lemma|def|abbrev|noncomputable|structure|class|instance|inductive)\b", text):
        return "line no longer starts a declaration"
    if label and label.rpartition(".")[2] not in text:
        return "linked declaration name has changed"


def check_snippets(pages):
    # Use the enclosing Lake environment but a separate Lean process for each
    # distinct file. An import or local instance in one snippet cannot fix another.
    seen = set()
    for page in pages:
        text = page.read_text(encoding="utf-8")
        for match in re.finditer(r"^```lean\s*\n(.*?)^```[ \t]*$", text, re.M | re.S):
            snippet = match[1]
            if snippet in seen:
                continue
            seen.add(snippet)
            line = text[:match.start()].count("\n") + 2
            print(f"Checking {page} from line {line}", flush=True)
            result = subprocess.run(
                ["lean", "-j2", "--stdin", "-DautoImplicit=false", "-DwarningAsError=true"],
                input=snippet, text=True, encoding="utf-8")
            if result.returncode:
                sys.exit(f"Lean failed in {page} from line {line}")
    if not seen:
        sys.exit("Found no Lean snippets")
    print(f"{len(seen)} distinct Lean snippets compiled")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true",
                        help="Also compile standalone snippets. Run with lake env after lake build.")
    args = parser.parse_args()
    errors = []
    num = 0
    pages = [Path("README.md"), Path("examples/README.md"), *sorted(Path("docs").rglob("*.md"))]
    for page in pages:
        in_code = False
        for i, line in enumerate(lines(page), 1):
            if line.startswith("```"):
                in_code = not in_code
            if in_code:
                continue
            for link in re.finditer(r"\]\(([^\s)]+)\)", line):
                before = line[:link.start()]
                if before.count("`") % 2:  # e.g. G[I](k) in inline code
                    continue
                label = re.search(r"\[`([\w.']+)`$", before)
                error = check_link(page, link[1], label[1] if label else None)
                if error:
                    errors.append(f"{page}:{i}: {error} in {link[1]}")
                num += 1
        if in_code:
            errors.append(f"{page}: unclosed code fence")

    try:
        starter_files(GUIDE.read_text(encoding="utf-8"),
                      Path("lean-toolchain").read_text(encoding="utf-8"), "0" * 40)
    except ValueError as err:
        errors.append(str(err))

    examples = {"Examples." + m.rpartition(".")[2]: m for m in TOPICS}
    if len(examples) != len(TOPICS):
        errors.append("Subject names must have distinct final components")
    base = Path("examples")
    if lines(base / "lean-toolchain") != lines(Path("lean-toolchain")):
        errors.append("The example and library toolchains must agree")
    files = {p.stem for p in (base / "Examples").glob("*.lean")}
    if (sorted(imports(base / "Examples.lean")) != sorted(examples)
            or files != {m.split(".")[1] for m in examples}):
        errors.append("Expected one example module per subject in examples/Examples.lean")
    for name, topic in examples.items():
        path = base / source(name)
        if not path.is_file() or imports(path) != [topic]:
            errors.append(f"{path} must import just {topic}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"{len(pages)} guides, {num} links, {len(examples)} subject examples OK (offline)")
    if args.lean:
        check_snippets(pages)


if __name__ == "__main__":
    main()
