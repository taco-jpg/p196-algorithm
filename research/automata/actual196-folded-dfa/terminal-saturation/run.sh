#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$tmp"
python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
python3 "$src/audit.py" "$src/models" lower "$src/../power-refinement/models" \
    "$src/../fifth-state/models" "$src/../transition-images/models" >audit.log
cmp audit.log "$src/models/audit.log"
if [ "${1:-quick}" != quick ]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/terminal.cpp" -o terminal
    python3 "$src/replay_native.py" "$tmp/terminal" "$src/models"
fi
if [ "${1:-quick}" = sat ]; then
    export CADICAL=${CADICAL:-cadical}
    trial() {
        local n=$1
        shift
        python3 "$src/synthesis.py" lower "$src/../power-refinement" \
            "$src/../fifth-state" "$src/../transition-images" "$tmp/terminal" "$tmp/k$n" \
            "$n" "$1" "$2" "$((11400+n))" 28 48 "$3" "$4" "$5"
    }
    for n in 45 51 58; do trial "$n" 5 48 126 0 0; done
    for n in 46 53 61; do trial "$n" 5 48 1 0 0; done
    for n in 49 57 63; do trial "$n" 4 48 1 1 0; done
    for n in 47 55; do trial "$n" 3 39 1 1 1; done
fi
echo 'PASS: saved 196 terminal proofs and exact successor failures replayed'
