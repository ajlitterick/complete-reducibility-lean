#!/usr/bin/env python3
"""Fail if any module imports from a higher layer, belongs to no layer, or is not built.

Layer order (lowest first): AlgGroups.LinearAlgebra < AlgGroups.Foundations < AlgGroups.RootData
< AlgGroups.Structure < ReductiveReps < CompleteReducibility. LinearAlgebra and RootData may import only
Mathlib and themselves. A module is built if the barrel file of its library imports it, directly or not.
Files under scripts/ are ignored. Run from the repository root: python3 scripts/check_layers.py
"""
import os, re, sys

TOPS = ("AlgGroups", "ReductiveReps", "CompleteReducibility")
LAYERS = [("AlgGroups.LinearAlgebra", 0), ("AlgGroups.Foundations", 1), ("AlgGroups.RootData", 2),
          ("AlgGroups.Structure", 3), ("ReductiveReps", 4), ("CompleteReducibility", 5)]
ALLOWED = {0: {0}, 2: {2}}  # LinearAlgebra and RootData: only themselves (and Mathlib)


def layer(mod):
    for prefix, n in LAYERS:
        if mod == prefix or mod.startswith(prefix + "."):
            return n
    return None


def imports(path):
    with open(path, encoding="utf-8") as f:
        return re.findall(r"^import\s+(\S+)", f.read(), re.M)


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
            lm = layer(me)
            if lm is None:
                bad.append(f"{me} belongs to no layer: add its folder to LAYERS")
                continue
            for dep in graph[me]:
                if dep.split(".")[0] not in TOPS:
                    continue
                ld = 3 if dep == "AlgGroups" else layer(dep)
                if ld is None:
                    continue  # reported when that module is visited
                if ld > lm or (lm in ALLOWED and ld not in ALLOWED[lm]):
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
