#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
dest=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentCounts)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cat ../P196_Certificate_Search_Round_2.zip.part?? >"$tmp/archive.zip"
cd "$tmp"
echo "3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip" | sha256sum --check -
python3 -m zipfile -e archive.zip base
(cd base && sha256sum -c --quiet SHA256SUMS)
ln -s base/filter*.dfa .
cp "$src/records.json" .
opt=unpack
if [ "${1:-quick}" = full ]; then
  opt=replay
  for tag in try search;do g++ -std=c++20 -O3 -Ibase "$src/$tag.cpp" -o "$tag";done
  for p in 0 1 2;do ./try 0 130 50 300000 "$p" >"try$p.out" 2>"try$p.log";done
  bash "$src/grid.sh"
  bash "$src/wider.sh"
fi
python3 "$src/verify.py" "$opt" | tee replay.log
cmp replay.log "$src/replay.log"
python3 "$src/generate.py" made |tee generation.log
cmp generation.log "$src/generation.log"
for p in made/*.lean;do cmp "$p" "$dest/${p##*/}";done
echo 'PASS: exact replay of all recorded paths and generated Lean inputs'
