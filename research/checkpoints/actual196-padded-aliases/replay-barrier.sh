#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
root=${P196_LEAN_OBJECTS:?Supply the original Lean source/object root including SUPPLIERS.txt entries}
root=$(realpath "$root")
while read -r m s o h; do
  [[ "$(git hash-object "$root/$m.lean")" == "$s" ]]
  [[ "$(git hash-object "$root/$m.olean")" == "$o" ]]
  echo "$h  $root/$m.olean" | sha256sum --check -
done < SUPPLIERS.txt
cp micro.py make_micro.py make_bundle.py SUPPLIERS.txt probe_layers.py image_search.py make_ranges.py strip.py "$work"
cd "$work"
python3 micro.py > micro.log
python3 make_micro.py > MicroTable.lean
python3 make_bundle.py "$root" > bundle.log
for f in micro.log micro528.dfa prefix164.json bundle.log; do cmp "$f" "$src/$f"; done
for m in MicroTable CombinedCuts; do cmp "$m.lean" "$src/$m.lean.in"; done
[[ "${1:-quick}" == lean ]] || exit 0
lean --version | grep -F 'version 4.19.0'
(cd "$root" && sha256sum -c "$src/dependencies.sha256")
export LEAN_PATH="$root:$work"
for m in PaddedAliases ImagePrefix ImagePadding ImageFork GuardRows GuardTable GuardLogic Guard196 ForwardPath BackReader FoldedRank ForwardTower BamCheck CollisionLayer ShortCuts PrefixBarrier ShortGuard MicroTable CombinedCuts MicroProof; do
  cp "$src/$m.lean.in" "$m.lean"
  timeout 1200 lean -j2 -o "$m.olean" "$m.lean" | tee "$m.log"
  cmp "$src/$m.log" "$m.log"
  if [[ -n "${CHECKER:-}" ]]; then "$CHECKER" -v "$m"; fi
done
