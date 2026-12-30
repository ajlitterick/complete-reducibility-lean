#!/usr/bin/env python3
"""Fail if any module imports from a higher layer, belongs to no layer, or is not built.

Layer order (lowest first): AlgGroups.LinearAlgebra < AlgGroups.Foundations < AlgGroups.RootData
< AlgGroups.Structure < ReductiveReps < CompleteReducibility < Papers.
LinearAlgebra and RootData may import only
Mathlib and themselves. A module is built if the barrel file of its library imports it, directly or not.
Files under scripts/ are ignored. Run from the repository root: python3 scripts/check_layers.py
"""
import os, re, sys

PAPERS = "Papers"
TOPS = ("AlgGroups", "ReductiveReps", "CompleteReducibility", PAPERS)
LAYERS = [("AlgGroups.LinearAlgebra", 0), ("AlgGroups.Foundations", 1), ("AlgGroups.RootData", 2),
          ("AlgGroups.Structure", 3), ("ReductiveReps", 4), ("CompleteReducibility", 5),
          (PAPERS, 6)]
ALLOWED = {0: {0}, 2: {2}}  # LinearAlgebra and RootData: only themselves (and Mathlib)


def layer(mod):
    if mod == "AlgGroups":
        return 3
    for prefix, n in LAYERS:
        if mod == prefix or mod.startswith(prefix + "."):
            return n
    return None


def imports(path):
    with open(path, encoding="utf-8") as f:
        return re.findall(r"^[ \t]*(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(\S+)",
                          f.read(), re.M)


bad = []
graph = {top: imports(top + ".lean") for top in TOPS}
for top in TOPS:
    for dp, _, fs in os.walk(top):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dp, f)
            me = os.path.splitext(p)[0].replace(os.sep, ".")
            graph[me] = imports(p)

# Check the barrel files too. A lower library must stay importable on its own.
for me, deps in graph.items():
    lm = layer(me)
    if lm is None:
        bad.append(f"{me} belongs to no layer: add its folder to LAYERS")
        continue
    for dep in deps:
        top = dep.split(".")[0]
        if top not in TOPS:
            if me.split(".")[0] == PAPERS and top != "Mathlib":
                bad.append(f"Unexpected dependency {me} -> {dep}")
            continue
        if dep not in graph:
            bad.append(f"Missing import {me} -> {dep}")
            continue
        ld = layer(dep)
        if ld is not None and (ld > lm or (lm in ALLOWED and ld not in ALLOWED[lm])):
            bad.append(f"{me} imports {dep}")

for top in TOPS:
    seen, todo = set(), [top]
    while todo:
        m = todo.pop()
        if m in graph and m not in seen:
            seen.add(m)
            todo += graph[m]
    bad += [f"{m} is not imported by {top}.lean, so it is not built"
            for m in sorted(graph) if m.startswith(top + ".") and m not in seen]

if bad:
    print("\n".join(bad))
    sys.exit(1)
print("layers OK")
