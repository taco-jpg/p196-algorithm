#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
lean=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/FortyFiveStateLowerBound)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$tmp"
python3 "$src/generate.py" "$src/plan.json" made
for module in made/*.lean; do cmp "$module" "$lean/${module##*/}"; done
python3 "$src/audit.py" "$src/models" >audit.log
cmp audit.log "$src/models/audit.log"
if [ "${1:-quick}" = scan ]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -std=c++20 -O3 -fopenmp -Ibase "$src/prefix.cpp" -o prefix
    export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
    ./prefix 95 7 45 >t95.matrix 2>t95.log
    ./prefix 190 7 54 >t190.matrix 2>t190.log
    sha256sum -c "$src/matrices.sha256"
    for n in 95 190; do cmp "t$n.log" "$src/discovery/t$n.log"; done
fi
if [ "${1:-quick}" = sat ]; then
    export CADICAL=${CADICAL:-cadical}
    python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
    (cd lower && sha256sum -c --quiet SHA256SUMS)
    for n in 44 46 56; do
        python3 "$src/enriched.py" lower "$src/../power-refinement" "$tmp/dense$n" "$n" 5 18 "$((9200+n))" 36 96
    done
    for n in 44 52 64; do
        python3 "$src/enriched.py" lower "$src/../power-refinement" "$tmp/sparse$n" "$n" 5 22 "$((9400+n))" 36 64
    done
fi
echo 'PASS: decimal paths, model failures and generated Lean sources replayed'
