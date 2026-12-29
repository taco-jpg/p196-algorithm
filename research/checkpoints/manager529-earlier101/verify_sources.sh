#!/usr/bin/env bash
set -euo pipefail
checkpoint="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN:?Set LEAN to the pinned Lean4.19 executable}"
: "${CHECKER:?Set CHECKER to the pinned official checker}"
: "${P196_LEAN_OBJECTS:?Set P196_LEAN_OBJECTS to the exact accepted object root}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 "$checkpoint/restore_objects.py" "$work"
export PATH="$(dirname "$LEAN"):$PATH"
export LEAN_PATH="$work"
cd "$work"
ulimit -v 8388608
for name in Earlier101SecondColumn Earlier101Canonical; do
    timeout 1200 "$LEAN" -o "P196/Direct196Nongrowth/$name.olean" "P196/Direct196Nongrowth/$name.lean" >"$name.compile.log" 2>&1
    timeout 1200 "$CHECKER" -v "P196.Direct196Nongrowth.$name" >"$name.replay.log" 2>&1
done
timeout 1200 "$LEAN" Audit101.lean >audit.log 2>&1
cmp Earlier101SecondColumn.compile.log "$checkpoint/logs/02_compile.log"
cmp Earlier101SecondColumn.replay.log "$checkpoint/logs/04_replay.log"
cmp Earlier101Canonical.compile.log "$checkpoint/logs/06_canonical_compile.log"
cmp Earlier101Canonical.replay.log "$checkpoint/logs/07_canonical_replay.log"
cmp audit.log "$checkpoint/logs/09_audit.log"
