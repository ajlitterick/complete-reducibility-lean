#!/usr/bin/env python3
"""Find a named declaration and a small import, without a Lean build."""
from argparse import ArgumentParser
from functools import lru_cache
import os
from pathlib import Path
import re

from check_layers import TOPICS, TOPS, closure, read_graph, source, source_lines

# Search source spellings only. The compiled declaration browser can also see
# generated names, fully qualified names and types.
HEAD = re.compile(
    r"^(?:@\[.*?\][ \t]+)?(?:(?:noncomputable|protected|scoped)[ \t]+)*"
    r"(theorem|lemma|def|abbrev|inductive|class|structure|instance)[ \t]+"
    r"(?:\(priority[ \t]*:=[^)]*\)[ \t]+)?([\w'.!?]+)")


def names(path):
    for line, text in source_lines(path):
        if m := HEAD.match(text):
            yield line, m[1], m[2].removeprefix("_root_.").rstrip(".")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="+", help="Parts of a name, ignoring case")
    parser.add_argument("--within", choices=[*TOPICS, *TOPS], help="Restrict to this import")
    parser.add_argument("--limit", type=int, default=8, help="Maximum results (default 8)")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("Use a positive limit.")
    os.chdir(Path(__file__).resolve().parents[1])
    graph = read_graph()
    areas = {s: closure(graph, s) for s in TOPICS}
    words = [s.casefold() for s in args.words]

    @lru_cache(None)
    def cost(mod):
        return len(closure(graph, mod))

    hits = []
    for mod in closure(graph, args.within) if args.within else graph:
        for line, kind, name in names(source(mod)):
            text = name.casefold()
            if all(word in text for word in words):
                exact = len(words) == 1 and words[0] in (text, text.rpartition(".")[2])
                hits.append((not exact, len(name), cost(mod), name, mod, line, kind))
    if not hits:
        parser.exit(1, "No match. Try a shorter name without the namespace, "
                    "or search the declaration browser.\n")
    for _, _, count, name, mod, line, kind in sorted(hits)[:args.limit]:
        print(f"{kind} {name}  ({source(mod).as_posix()}:{line})")
        print(f"  import {mod}  ({count} project {'module' if count == 1 else 'modules'})")
        via = sorted((len(reach), topic) for topic, reach in areas.items() if mod in reach)
        if via:
            print(f"  Smallest subject import  {via[0][1]} ({via[0][0]})")
    if len(hits) > args.limit:
        print(f"Showing {args.limit} of {len(hits)} matches. Use --limit for more.")


if __name__ == "__main__":
    main()
