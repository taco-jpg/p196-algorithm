#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
lean=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/PowerRefinement)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$tmp"
python3 "$src/generate.py" "$src/powers.log" made
for module in made/*.lean; do cmp "$module" "$lean/${module##*/}"; done
python3 "$src/audit_models.py" "$src/models" >audit.log
cmp audit.log "$src/models/audit.log"
if [ "${1:-quick}" = full ]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    for name in powers long18; do
        g++ -std=c++20 -O3 -Ibase "$src/$name.cpp" -o "$name"
        "./$name" >"$name.log"
        cmp "$name.log" "$src/$name.log"
    done
fi
if [ "${1:-quick}" = sat ]; then
    export CADICAL=${CADICAL:-cadical}
    python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
    (cd lower && sha256sum -c --quiet SHA256SUMS)
    for n in 44 52 64; do
        python3 "$src/synthesis.py" lower "$src" "$tmp/k$n" "$n" 63 5 16 "$((7800+n))" 45
    done
fi
echo 'PASS: the published histories, models and generated Lean data replay exactly'
