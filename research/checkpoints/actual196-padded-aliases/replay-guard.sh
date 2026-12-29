#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
cp strip.py make_ranges.py emit_guard.py image_search.py make_guard.py make_table.py "$work"
cd "$work"
python3 make_ranges.py > ranges.json
python3 emit_guard.py
python3 make_guard.py
python3 make_table.py > GuardTable.lean
for file in filter528.dfa filter528-labels.json ranges.json; do cmp "$file" "$src/$file"; done
for m in GuardRows GuardTable; do cmp "$m.lean" "$src/$m.lean.in"; done
[[ "${1:-quick}" == lean ]] || exit 0
lean --version | grep -F 'version 4.19.0'
(cd "$src/../../../lean" && sha256sum -c "$src/dependencies.sha256")
export LEAN_PATH="${P196_LEAN_OBJECTS:?Supply parent dependency root}:$work"
for m in PaddedAliases ImagePrefix ImagePadding ImageFork GuardRows GuardTable GuardLogic Guard196; do
  cp "$src/$m.lean.in" "$m.lean"
  timeout 1200 lean -j2 -o "$m.olean" "$m.lean" | tee "$m.log"
  cmp "$src/$m.log" "$m.log"
  if [[ -n "${CHECKER:-}" ]]; then "$CHECKER" -v "$m"; fi
done
