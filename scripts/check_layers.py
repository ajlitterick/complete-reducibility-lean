#!/usr/bin/env python3
"""Fail if any module imports from a higher layer.

Layer order (lowest first): AlgGroups.Foundations < AlgGroups.RootData < AlgGroups.Structure
< ReductiveReps < CompleteReducibility. RootData may import only Mathlib and RootData. Files under Drafts/ and
scripts/ are ignored. Run from the repository root: python3 scripts/check_layers.py
"""
import os, re, sys

LAYERS = [("AlgGroups.Foundations", 0), ("AlgGroups.RootData", 1), ("AlgGroups.Structure", 2),
          ("ReductiveReps", 3), ("CompleteReducibility", 4)]
ALLOWED = {1: {1}}  # RootData: only RootData (and Mathlib)


def layer(mod):
    for prefix, n in LAYERS:
        if mod == prefix or mod.startswith(prefix + "."):
            return n
    return None


bad = []
for top in ("AlgGroups", "ReductiveReps", "CompleteReducibility"):
    for dp, _, fs in os.walk(top):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(dp, f)
            me = os.path.splitext(p)[0].replace("/", ".")
            lm = layer(me)
            for line in open(p, encoding="utf-8"):
                m = re.match(r"import\s+(\S+)", line)
                if not m:
                    continue
                dep = m.group(1)
                if dep == "AlgGroups":
                    ld = 2
                else:
                    ld = layer(dep)
                if ld is None:
                    continue
                if ld > lm or (lm in ALLOWED and ld not in ALLOWED[lm]):
                    bad.append(f"{me} imports {dep}")
if bad:
    print("\n".join(bad))
    sys.exit(1)
print("layers OK")
