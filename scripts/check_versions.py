#!/usr/bin/env python3
"""Compare a project's declared Lean toolchain and shared Lake pins to this checkout."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import sys

LIBRARY = Path(__file__).resolve().parents[1]


def pins(root):
    toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = root / "lake-manifest.json"
    deps = {}
    for pkg in json.loads(manifest.read_text(encoding="utf-8"))["packages"]:
        name = pkg["name"]
        if name in deps:
            raise ValueError(f"Duplicate entry for {name} in {manifest}")
        deps[name] = pkg.get("rev") if pkg.get("type") == "git" else "(local path)"
    return toolchain, deps


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path, default=Path.cwd(),
                        help="Project to check after lake update (default is the current directory)")
    args = parser.parse_args()
    try:
        lean, expected = pins(LIBRARY)
        actual, resolved = pins(args.project)
    except (KeyError, OSError, TypeError, ValueError) as e:
        sys.exit(f"Could not read version pins ({e}). Check the project root and run lake update.")

    if not lean or "mathlib" not in expected or any(
            not re.fullmatch("[0-9a-f]{40}", rev or "") for rev in expected.values()):
        sys.exit("Expected a pinned toolchain and Git dependencies in the library.")
    differences = []
    if actual != lean:
        differences.append(f"Lean requires {lean}, found {actual}")
    for package, rev in expected.items():
        found = resolved.get(package, "(missing)")
        if rev != found:
            differences.append(f"{package} requires {rev}, found {found}")
    if differences:
        sys.exit("Different pins from this library\n" + "\n".join(differences) +
                 "\nReview the toolchain, explicit requirements and manifest before building.")

    print(f"Matching pins for {lean} and {len(expected)} dependencies "
          f"(Mathlib {expected['mathlib']}).")


if __name__ == "__main__":
    main()
