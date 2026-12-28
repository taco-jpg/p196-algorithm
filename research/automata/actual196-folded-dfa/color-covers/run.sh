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
fibers="$src/../fiber-covers"
letters="$src/../letter-covers"
library="$src/../power-refinement"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$library/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers" "$fibers/models" "$letters/models")
native=()
lean=()
if [[ "$mode" = lean ]]; then lean=(--lean "$(command -v "${LEAN:-lean}")"); fi
if [[ "$mode" = native || "$mode" = sat || "$mode" = resume ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    native=(--native "$workdir/quotient")
fi
python3 "$src/audit_color.py" "$library" "$older" "$fibers" "$letters" "$src" "$workdir" \
    "${history[@]}" "${native[@]}" "${lean[@]}"
python3 "$src/fiber_cliques.py" "$library" "$older" "$shortest" "$workdir/cliques.json" \
    "$shortest" "$older/covers" "$fibers/models" "$letters/models" "$src/models"
cmp "$src/cliques.json" "$workdir/cliques.json"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    trial() {
        local name=$1 parent=$2 tags=$3 kind=$4 rounds=$5 seed=$6 seconds=$7
        shift 7
        python3 "$src/color_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/$parent.json" \
            "$tags" "$kind" "$workdir/quotient" "$solver" "$workdir/$name" "$rounds" "$seed" "$seconds" \
            "${history[@]}" "$@"
    }
    if [[ "$mode" = sat ]]; then
        python3 "$letters/letter_cover.py" "$library" "$older" "$fibers" "$shortest/k50p48/000.json" \
            function "$workdir/quotient" "$solver" "$workdir/map-50" 48 15500 15 "${history[@]}"
        mkdir "$workdir/early"
        ln -s "$src/models/map-50" "$workdir/early/map-50"
        trial color-perm k45p72/000 3 permutation 32 16100 14 "$workdir/early"
        ln -s "$src/models/color-perm" "$workdir/early/color-perm"
        trial color-map k45p72/000 2 function 32 16200 14 "$workdir/early"
        ln -s "$src/models/color-map" "$workdir/early/color-map"
        trial color-all k45p72/000 2 function 24 16300 18 "$workdir/early" --allow-uniform
        trial color-50 k50p48/000 2 function 24 16400 18 "$workdir/early" --allow-uniform
    else
        trial color-ternary-50 k50p48/000 3 function 48 16500 18 "$src/models" --allow-uniform
    fi
fi
