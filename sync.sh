#!/usr/bin/env bash
# Copy the library sources into this repository from the shared Lean project where they are
# developed and checked. There the modules are called `Workbench.CompleteReducibility.*` and
# `Workbench.CRTori.*`; here they are `CompleteReducibility.*` and `CompleteReducibility.Structure.*`.
# Usage: bash sync.sh [path-to-workbench]
set -euo pipefail
W="${1:-$HOME/claude-compute/lean/workbench}"
here="$(cd "$(dirname "$0")" && pwd)"
rm -rf "$here/CompleteReducibility" "$here/CompleteReducibility.lean" "$here/Workbench"
mkdir -p "$here/CompleteReducibility/Structure"
# ChevalleyReductive is an unfinished draft that does not compile; Structure/Luna replaces it.
rsync -a --exclude='*Scratch*' --exclude='ChevalleyReductive.lean' --include='*/' \
  --include='*.lean' --exclude='*' \
  "$W/Workbench/CompleteReducibility/" "$here/CompleteReducibility/"
rsync -a --exclude='*Scratch*' --exclude='LunaStub.lean' --exclude='AxiomAudit.lean' \
  --include='*.lean' --exclude='*' "$W/Workbench/CRTori/" "$here/CompleteReducibility/Structure/"
cp "$W/Workbench/CompleteReducibility.lean" "$here/CompleteReducibility.lean"
find "$here/CompleteReducibility" "$here/CompleteReducibility.lean" -name '*.lean' -print0 |
  xargs -0 sed -i -e 's#Workbench\.CompleteReducibility#CompleteReducibility#g' \
                  -e 's#Workbench/CompleteReducibility#CompleteReducibility#g' \
                  -e 's#Workbench\.CRTori#CompleteReducibility.Structure#g'
cp "$W/lean-toolchain" "$here/lean-toolchain"
sed 's/"name": "workbench"/"name": "completeReducibility"/' "$W/lake-manifest.json" \
  > "$here/lake-manifest.json"
if grep -rn 'Workbench' "$here/CompleteReducibility" "$here/CompleteReducibility.lean"; then
  echo "sync.sh: leftover 'Workbench' references (listed above)" >&2
  exit 1
fi
