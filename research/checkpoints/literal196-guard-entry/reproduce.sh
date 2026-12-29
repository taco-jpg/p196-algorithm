#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${P196_OBJECTS:?Directory containing the pinned main P196 object tree}"
: "${JOINS:?Absolute path to the cf9c0805 actual196-exact-cell-joins checkpoint}"
: "${CHECKER:?Absolute path to the Lean 4.19.0 checker}"
lean --version | grep -F 'version 4.19.0'
sha256sum -c SHA256SUMS
src="$PWD"
work="$(mktemp -d)"
echo "Reproduction directory $work"
python3 - "$P196_OBJECTS" "$JOINS" "$work" <<'PY'
import json, gzip, sys, hashlib, base64
from pathlib import Path
root, joins, work = map(Path,sys.argv[1:])
pins=json.loads(Path('providers.json').read_text())
for name,p in pins['main'].items():
    b=(root/(name.replace('.','/')+'.olean')).read_bytes()
    assert hashlib.sha256(b).hexdigest()==p['object_sha256'],name
for name,p in pins['peer'].items():
    b=gzip.decompress(base64.b64decode((joins/'objects'/(name+'.olean.gz.b64')).read_bytes()))
    assert hashlib.sha256(b).hexdigest()==p['object_sha256'],name
    (work/(name+'.olean')).write_bytes(b)
PY
export LEAN_PATH="$work:$P196_OBJECTS"
cd "$work"
for mod in WidthFiveEntry AttachTail ShortGuardEight WidthFiveSwitch; do
  cp "$src/$mod.lean.in" "$mod.lean"
  cp "$src/${mod}Audit.lean.in" "${mod}Audit.lean"
  lean -j2 -o "$mod.olean" "$mod.lean"
  sha256sum "$mod.olean" > "$mod.digest"
  "$CHECKER" -v "$mod"
  lean -j2 "${mod}Audit.lean" > "$mod.audit"
  diff -u <(sed '1,2d;/^exit: /,$d' "$src"/receipts/"$mod".*.audit.log) "$mod.audit"
  sha256sum -c "$mod.digest"
done
