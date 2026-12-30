#!/usr/bin/env bash
set -euo pipefail
checkpoint="$(cd "$(dirname "$0")" && pwd)"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
case "${1:-cycle}" in
  checks)
    : "${PADDED_SOURCE:?Set PADDED_SOURCE to the exact accepted PaddedAliases source}"
    cp "$checkpoint/matrix_guard.py" "$checkpoint/learner_guard.py" "$checkpoint/check_guard_implementation.py" "$checkpoint/check_learner_adapter.py" "$work/"
    python3 "$work/check_guard_implementation.py" --padded-source "$PADDED_SOURCE"
    python3 "$work/check_learner_adapter.py"
    cmp "$work/IMPLEMENTATION_CHECK.json" "$checkpoint/IMPLEMENTATION_CHECK.json"
    cmp "$work/ADAPTER_CHECK.json" "$checkpoint/ADAPTER_CHECK.json"
    exit 0
    ;;
  cycle) ;;
  *) exit 2 ;;
esac
: "${LEAN:?Set LEAN to the pinned Lean4.19 executable}"
: "${CHECKER:?Set CHECKER to the pinned official checker}"
: "${P196_LEAN_OBJECTS:?Set P196_LEAN_OBJECTS to the accepted25-module object directory}"
: "${PADDED_OBJECTS:?Set PADDED_OBJECTS to the accepted PaddedAliases object directory}"
python3 - "$checkpoint" "$P196_LEAN_OBJECTS" "$PADDED_OBJECTS" <<'PYCODE'
import hashlib,json,sys
from pathlib import Path
checkpoint,objects,padded=map(Path,sys.argv[1:])
manifest=json.loads((checkpoint/'DEPENDENCIES.json').read_text())
for row in manifest['dependencies']:
    directory=padded if row['module']=='PaddedAliases' else objects
    p=directory/row['object_path']
    if hashlib.sha256(p.read_bytes()).hexdigest()!=row['object_sha256']:
        raise SystemExit('Object hash mismatch: '+str(p))
for row in manifest['accepted_checkpoint_dependencies']:
    p=checkpoint/row['object_path']
    if hashlib.sha256(p.read_bytes()).hexdigest()!=row['object_sha256']:
        raise SystemExit('Checkpoint object hash mismatch: '+str(p))
PYCODE
cp "$checkpoint/ZeroOrbitGuard.olean" "$checkpoint/LinearZeroGuard.olean" "$work/"
cp "$checkpoint/CycleZeroGuard.lean.in" "$work/CycleZeroGuard.lean"
export PATH="$(dirname "$LEAN"):$PATH"
export LEAN_PATH="$P196_LEAN_OBJECTS:$PADDED_OBJECTS:$work"
cd "$work"
"$LEAN" --version
ulimit -v 8388608
timeout 1200 "$LEAN" -j1 -o CycleZeroGuard.olean CycleZeroGuard.lean >compile.log 2>&1
timeout 1200 "$CHECKER" -v CycleZeroGuard >replay.log 2>&1
cmp compile.log "$checkpoint/attempts/cycle02.log"
cmp replay.log "$checkpoint/cycle_replay.log"
sha256sum CycleZeroGuard.olean
