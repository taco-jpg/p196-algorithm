#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
sha256sum -c FINAL528.sha256
sha256sum -c BARRIER.sha256
cp strip.py image_search.py make_ranges.py probe_layers.py probe68.py depth68.py emit68_initial.py split68.py stage68.sh "$work/"
mkdir "$work/pending"
base64 -d pending68.tar.gz.b64 | tar -C "$work/pending" -xz
cd "$work"
python3 probe68.py > probe68.log
python3 depth68.py > depth68.log
python3 emit68_initial.py > emit68.log
cmp Upper68.lean "$src/attempts/Upper68.unsplit.lean.txt"
python3 split68.py > split68.log
for f in probe68.log depth68.log survey68.json emit68.log split68.log Upper68.modules Lower68.modules Inner68.modules; do cmp "$f" "$src/$f"; done
while read -r m; do cmp "$m.lean" "$src/$m.lean.in"; done < Upper68.modules
for m in $(cat Lower68.modules Inner68.modules); do cmp "$m.lean" "pending/$m.lean"; done
echo 'All 55 generated sources match.'
[[ "${1:-quick}" == lean ]] || exit 0
root=$(realpath "${P196_LEAN_OBJECTS:?Source and object root containing the pinned providers}")
export CHECKER=$(realpath "${CHECKER:?Standalone checker executable}")
lean --version | grep -F 'version 4.19.0'
(cd "$root" && sha256sum -c "$src/dependencies.sha256")
while read -r m s o h; do
  [[ "$(git hash-object "$root/$m.lean")" == "$s" ]]
  [[ "$(git hash-object "$root/$m.olean")" == "$o" ]]
  echo "$h  $root/$m.olean" | sha256sum --check -
done < "$src/SUPPLIERS.txt"
export LEAN_PATH="$root:$work"
for m in PaddedAliases ImagePrefix ImagePadding ImageFork GuardRows GuardTable GuardLogic Guard196 ForwardPath BackReader FoldedRank ForwardTower BamCheck CollisionLayer ShortCuts PrefixBarrier ShortGuard MicroTable CombinedCuts MicroProof Alias68 SevenBarrier FirstTwo Width68; do
  cp "$src/$m.lean.in" "$m.lean"
  if [[ "$m" == Width68 ]]; then bash stage68.sh Upper68; fi
  timeout 1200 lean -j2 -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
  cmp "$src/$m.log" "$m.log"
  timeout 1200 "$CHECKER" -v "$m"
done
