#!/usr/bin/env bash
# Copy the library sources from the shared Lean project where they are developed and checked
# into this repository. Usage: bash sync.sh [path-to-workbench]
set -euo pipefail
W="${1:-$HOME/claude-compute/lean/workbench}"
here="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$here/Workbench"
rsync -a --delete --include='*/' --include='*.lean' --exclude='*' \
  "$W/Workbench/CompleteReducibility/" "$here/Workbench/CompleteReducibility/"
cp "$W/Workbench/CompleteReducibility.lean" "$here/Workbench/CompleteReducibility.lean"
cp "$W/lean-toolchain" "$W/lake-manifest.json" "$here/"
