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
library="$src/../power-refinement"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$src/../power-refinement/models" "$src/../fifth-state/models" "$workdir/lower"
    "$older/covers" "$fibers/models")
native=()
lean=()
if [[ "$mode" = lean ]]; then
    lean=(--lean "$(command -v "${LEAN:-lean}")")
fi
if [[ "$mode" = native || "$mode" = sat || "$mode" = resume ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    native=(--native "$workdir/quotient")
fi
python3 "$fibers/audit_fibers.py" "$library" "$older" "$src/models" "${history[@]}" "${native[@]}"
python3 "$src/audit_letters.py" "$library" "$older" "$fibers" "$src" "$workdir" "$(command -v python3)" \
    "${history[@]}" "${native[@]}" "${lean[@]}"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    trial() {
        local name=$1 parent=$2 kind=$3 rounds=$4 seed=$5
        shift 5
        python3 "$src/letter_cover.py" "$library" "$older" "$fibers" "$shortest/$parent.json" \
            "$kind" "$workdir/quotient" "$solver" "$workdir/$name" "$rounds" "$seed" 15 \
            "${history[@]}" "$@"
    }
    if [[ "$mode" = sat ]]; then
        python3 "$fibers/permutation_cover.py" "$library" "$older" "$shortest/k50p48/000.json" \
            "$workdir/quotient" "$solver" "$workdir/mixed-50" mixed 60 14300 12 "${history[@]}"
        trial perm-45 k45p72/000 permutation 48 15100
        trial map-45 k45p72/000 function 48 15200
        trial perm-50 k50p48/000 permutation 32 15300 "$src/models"
    else
        trial map-50 k50p48/000 function 48 15500 "$src/models"
    fi
fi
