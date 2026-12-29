#!/usr/bin/env bash
set -euo pipefail
checkpoint="$(cd "$(dirname "$0")" && pwd)"
: "${LEAN:?Set LEAN to the pinned Lean4.19 executable}"
: "${CHECKER:?Set CHECKER to the pinned official checker}"
: "${P196_LEAN_OBJECTS:?Set P196_LEAN_OBJECTS to the accepted25-module object directory}"
: "${PADDED_OBJECTS:?Set PADDED_OBJECTS to the accepted PaddedAliases object directory}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
python3 - "$checkpoint" "$P196_LEAN_OBJECTS" "$PADDED_OBJECTS" <<'PYCODE'
import hashlib,json,sys
from pathlib import Path
checkpoint,objects,padded=map(Path,sys.argv[1:])
for row in json.loads((checkpoint/'DEPENDENCIES.json').read_text())['dependencies']:
    directory=padded if row['module']=='PaddedAliases' else objects
    p=directory/row['object_path']
    if hashlib.sha256(p.read_bytes()).hexdigest()!=row['object_sha256']:
        raise SystemExit('Object hash mismatch: '+str(p))
PYCODE
export PATH="$(dirname "$LEAN"):$PATH"
export LEAN_PATH="$P196_LEAN_OBJECTS:$PADDED_OBJECTS:$work"
cd "$work"
"$LEAN" --version
ulimit -v 8388608
for module in ZeroOrbitGuard LinearZeroGuard; do
    cp "$checkpoint/$module.lean.in" "$module.lean"
    timeout 1200 "$LEAN" -j1 -o "$module.olean" "$module.lean" >"$module.compile.log" 2>&1
    timeout 1200 "$CHECKER" -v "$module" >"$module.replay.log" 2>&1
done
cmp ZeroOrbitGuard.compile.log "$checkpoint/attempts/02.log"
cmp LinearZeroGuard.compile.log "$checkpoint/attempts/linear01.log"
cmp ZeroOrbitGuard.replay.log "$checkpoint/replay.log"
cmp LinearZeroGuard.replay.log "$checkpoint/linear_replay.log"
sha256sum ZeroOrbitGuard.olean LinearZeroGuard.olean
