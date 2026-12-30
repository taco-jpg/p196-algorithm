#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
lean=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/AdjacentSwaps)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cat ../P196_Certificate_Search_Round_2.zip.part?? >"$tmp/archive.zip"
cd "$tmp"
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
python3 -m zipfile -e archive.zip base
(cd base && sha256sum -c --quiet SHA256SUMS)
if [ "${1:-quick}" = full ]; then
    g++ -std=c++20 -O3 -Ibase "$src/swaps.cpp" -o swaps
    g++ -std=c++20 -O3 -Ibase "$src/affine.cpp" -o affine
    ./swaps 500 80 >swaps.log
    ./affine >affine.log
    for name in swaps.log affine.log; do cmp "$name" "$src/$name"; done
fi
python3 "$src/check_affine.py" "$src/affine.log" base
python3 "$src/generate.py" "$src/swaps.log" made
for module in made/*.lean; do cmp "$module" "$lean/${module##*/}"; done
echo 'PASS: checked all recorded contradictions and exact Lean witness sources'
