#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
if [[ "$mode" = sat || "$mode" = resume ]]; then
    echo "Synthesis replay directory $workdir"
else
    trap 'rm -rf "$workdir"' EXIT
fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$workdir"
python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
shortest="$src/../shortest-terminal-paths/models"
older="$src/../parity-covers"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$src/../power-refinement/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers")
native=()
if [[ "$mode" != quick ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    native=(--native "$workdir/quotient")
fi
python3 "$src/audit_fibers.py" "$src/../power-refinement" "$older" "$src/models" "${history[@]}" "${native[@]}"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    trial() {
        local name=$1 parent=$2 kind=$3 rounds=$4 seed=$5
        shift 5
        python3 "$src/permutation_cover.py" "$src/../power-refinement" "$older" "$shortest/$parent.json" \
            "$workdir/quotient" "$solver" "$workdir/$name" "$kind" "$rounds" "$seed" 12 \
            "${history[@]}" "$@"
    }
    if [[ "$mode" = sat ]]; then
        # The archived parity search ordered its paths before the older parity cuts.
        ln -s "$older/covers" "$workdir/z-parity-history"
        ln -s "$shortest" "$workdir/a-shortest-history"
        python3 "$older/lift.py" "$src/../power-refinement" "$shortest/k52p72/001.json" \
            "$workdir/quotient" "$solver" "$workdir/parity-52" 2 32 13500 12 \
            "$workdir/a-shortest-history" "${history[@]:1:5}" "$workdir/z-parity-history"
        trial mixed-52 k52p72/001 mixed 32 14100
        trial reset-45 k45p72/000 reset 28 14200
    else
        trial next-mixed k50p48/000 mixed 60 14300 "$src/models"
    fi
fi
