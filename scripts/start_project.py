#!/usr/bin/env python3
"""Write the starter project from the guide or a subject example."""
from argparse import ArgumentParser
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GUIDE = Path("docs/getting-started.md")
URL = "https://github.com/ajlitterick/complete-reducibility-lean"
PLACEHOLDER = "<40-character commit ID>"


def starter_files(guide, toolchain, commit, url=URL):
    """Keep the three files in the instructions as the single source of truth."""
    files = {}
    for lang, name in (("text", "lean-toolchain"), ("toml", "lakefile.toml"),
                       ("lean", "First.lean")):
        blocks = re.findall(rf"^```{lang}\n(.*?)^```[ \t]*$", guide, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError(f"Expected one {lang} block in {GUIDE}")
        files[name] = blocks[0]
    if files["lean-toolchain"].strip() != toolchain.strip():
        raise ValueError(f"Toolchain in {GUIDE} differs from lean-toolchain")
    config = files["lakefile.toml"]
    if config.count(URL) != 1 or config.count(PLACEHOLDER) != 1:
        raise ValueError(f"Check the dependency and revision in {GUIDE}")
    files["lakefile.toml"] = config.replace(URL, url).replace(PLACEHOLDER, commit)
    return files


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New directory to create")
    parser.add_argument("--topic", metavar="NAME",
                        help="Start with a subject example, such as Tori or Relative")
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--local", action="store_true",
                        help="Use a local Git URL for testing an unpublished commit")
    source.add_argument("--path", action="store_true",
                        help="Use these files directly, including uncommitted edits")
    args = parser.parse_args()

    if args.directory.exists():
        sys.exit(f"{args.directory} already exists. Choose a new directory.")

    def git(*flags):
        return subprocess.check_output(["git", *flags], cwd=ROOT, encoding="utf-8")

    if args.path:
        revision = None
    else:
        if not (ROOT / ".git").exists():
            sys.exit("Use a Git checkout, --path, or the instructions in docs/getting-started.md.")
        if args.local and git("rev-parse", "--is-shallow-repository").strip() != "false":
            sys.exit("Lake needs a full Git checkout for --local. Use --path with a shallow copy.")
        revision = git("rev-parse", "HEAD").strip()

    def read(path):
        if revision is None:
            return (ROOT / path).read_text(encoding="utf-8")
        # The project must match the installed commit even in a modified checkout.
        return git("show", f"{revision}:{path}")

    files = starter_files(read(GUIDE.as_posix()), read("lean-toolchain"),
                          revision or PLACEHOLDER, ROOT.as_uri() if args.local else URL)
    if args.path:
        dep = f'git = "{URL}"\nrev = "{PLACEHOLDER}"'
        if dep not in files["lakefile.toml"]:
            sys.exit(f"Unexpected Git dependency format in {GUIDE}")
        path = json.dumps(ROOT.as_posix(), ensure_ascii=False)
        files["lakefile.toml"] = files["lakefile.toml"].replace(dep, f"path = {path}")

    if args.topic is not None:
        names = re.findall(r"^import Examples\.(\w+)$", read("examples/Examples.lean"), re.M)
        if args.topic not in names:
            parser.error("Choose a topic from " + ", ".join(names))
        files["First.lean"] = read(f"examples/Examples/{args.topic}.lean")

    args.directory.mkdir(parents=True)
    for name, text in files.items():
        with (args.directory / name).open("x", encoding="utf-8") as f:
            f.write(text)
    dependency = f"revision {revision}" if revision else f"local source {ROOT}"
    print(f"Created {args.directory} using {dependency}.")
    print(f"Follow the build instructions in {GUIDE}.")


if __name__ == "__main__":
    main()
