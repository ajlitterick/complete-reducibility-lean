#!/usr/bin/env python3
"""Check the library graph from the repository root. See also module_list.py."""
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
import re
import sys

TOPS = ("AlgGroups", "ReductiveReps", "CompleteReducibility", "Papers")
LAYERS = {"AlgGroups.LinearAlgebra": 0, "AlgGroups.Foundations": 1,
          "AlgGroups.RootData": 2, "AlgGroups.Structure": 3,
          "ReductiveReps": 4, "CompleteReducibility": 5, "Papers": 6}
# Layer of each subject import. LinearAlgebra and RootData are self-contained.
TOPICS = {
    "AlgGroups.Points": 1,
    "AlgGroups.LieAlgebras": 1,
    "AlgGroups.Cocharacters": 3,
    "AlgGroups.Parabolics": 3,
    "AlgGroups.Tori": 3,
    "AlgGroups.RootSystems": 2,
    "AlgGroups.RootDatum": 3,
    "AlgGroups.Isogenies": 3,
    "AlgGroups.Quotients": 3,
    "AlgGroups.ClassicalGroups": 3,
    "ReductiveReps.Rational": 4,
    "ReductiveReps.Semisimplicity": 4,
    "ReductiveReps.Weights": 4,
    "ReductiveReps.HighestWeight": 4,
    "CompleteReducibility.Absolute": 5,
    "CompleteReducibility.Relative": 5,
    "CompleteReducibility.Rationality": 5,
    "CompleteReducibility.Separability": 5,
}
# Keep the largest special calculations opt-in, including indirect imports.
SPECIAL = ("AlgGroups.RootData.LeviSubsystems",
           "AlgGroups.Structure.G2.Integral", "AlgGroups.Structure.RootDatum.E8Form",
           "ReductiveReps.Existence.E8", "ReductiveReps.SmallModules",
           "CompleteReducibility.SerreRankBound")


def under(name, prefix):
    return name == prefix or name.startswith(prefix + ".")


def layer(mod):
    if mod == "AlgGroups":
        return 3
    if mod in TOPICS:
        return TOPICS[mod]
    return next((n for prefix, n in LAYERS.items() if under(mod, prefix)), None)


def source(mod):
    return Path(*mod.split(".")).with_suffix(".lean")


def source_lines(path):
    """Ignore comments when reading project import and declaration lines."""
    code = re.compile(r'/-|--|"(?:[^"\\]|\\.)*"')
    block = re.compile(r"/-|-/")
    depth = 0
    with path.open(encoding="utf-8") as stream:
        for number, line in enumerate(stream, 1):
            parts = []
            start = 0
            while token := (block if depth else code).search(line, start):
                if depth == 0:
                    parts.append(line[start:token.start()])
                    if token[0] == "--":
                        break
                if token[0] == "/-":
                    parts.append(" ")
                    depth += 1
                elif token[0] == "-/":
                    depth -= 1
                else:
                    parts.append(token[0])  # String literal.
                start = token.end()
            else:
                if depth == 0:
                    parts.append(line[start:])
            yield number, "".join(parts)
    if depth:
        sys.exit(f"{path}: unfinished block comment")


def imports(path):
    # The project uses ordinary Lean files with one import per line.
    result = []
    for number, text in source_lines(path):
        line = text.strip()
        if not line or line in ("prelude", "module"):
            continue
        match = re.fullmatch(r"(?:public\s+)?(?:meta\s+)?import\b(.*)", line)
        if not match:
            break  # First declaration ends the import header.
        dep = match[1].strip()
        if not re.fullmatch(r"[\w.]+", dep):
            sys.exit(f"{path}:{number}: expected one module name in {line!r}")
        result.append(dep)
    return result


def read_graph():
    return {".".join(path.with_suffix("").parts): imports(path)
            for top in TOPS for path in [source(top), *sorted(Path(top).rglob("*.lean"))]}


def closure(graph, root):
    """Distinct project modules, including root. External dependencies are excluded."""
    seen, todo = set(), [root]
    while todo:
        mod = todo.pop()
        if mod in graph and mod not in seen:
            seen.add(mod)
            todo.extend(graph[mod])
    return seen


def errors(graph):
    try:
        TopologicalSorter(graph).prepare()
    except CycleError as err:
        yield f"Import cycle {err.args[1]}"
    for me, deps in graph.items():
        level = layer(me)
        if level is None:
            yield f"Unknown layer for {me}"
            continue
        if len(deps) != len(set(deps)):
            yield f"Repeated import in {me}"
        for dep in deps:
            if under(dep, "Mathlib"):
                continue
            if dep not in graph:
                yield f"Missing or external import {me} -> {dep}"
                continue
            other = layer(dep)
            if other is not None and (other > level or (level in (0, 2) and level != other)):
                yield f"Layer violation {me} -> {dep}"
            if me not in TOPS and dep in TOPS:
                yield f"Whole-library import {me} -> {dep}"

    # The same source modules must be reachable when building each library alone.
    for top in TOPS:
        reached = closure(graph, top)
        for mod in graph:
            if under(mod, top) and mod not in reached:
                yield f"{mod} is unreachable from {top}"
    for topic in TOPICS:
        if topic not in graph:
            yield f"Missing subject import {topic}"
        for mod in sorted(closure(graph, topic)):
            if any(under(mod, prefix) for prefix in SPECIAL):
                yield f"{topic} pulls in {mod}"
            for umbrella in ("Mathlib", "Mathlib.Tactic"):
                if umbrella in graph[mod]:
                    yield f"{topic} pulls in {umbrella} via {mod}"


if __name__ == "__main__":
    graph = read_graph()
    problems = list(errors(graph))
    if problems:
        sys.exit("\n".join(problems))
    print(f"layers OK ({len(graph)} modules, {len(TOPICS)} subject imports)")
