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
colors="$src/../color-covers"
library="$src/../power-refinement"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$library/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers"
    "$fibers/models" "$letters/models" "$colors/models")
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
python3 "$colors/fiber_cliques.py" "$library" "$older" "$shortest" "$workdir/cliques.json"     "$shortest" "$older/covers" "$fibers/models" "$letters/models" "$colors/models" >/dev/null
cmp "$colors/cliques.json" "$workdir/cliques.json"
python3 "$src/audit_budget.py" "$library" "$older" "$fibers" "$letters" "$colors" "$workdir/cliques.json"     "$src" "$workdir" "${history[@]}" "${native[@]}" "${lean[@]}"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    run_budget() {
        local name=$1 base=$2 extra=$3 rounds=$4 seed=$5 seconds=$6
        shift 6
        python3 "$src/budget_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/$base.json"             "$workdir/cliques.json" "$base" "$extra" "$workdir/quotient" "$solver" "$workdir/$name"             "$rounds" "$seed" "$seconds" "${history[@]}" "$@"
    }
    if [[ "$mode" = sat ]]; then
        python3 "$colors/color_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/k50p48/000.json"             3 function "$workdir/quotient" "$solver" "$workdir/color-ternary-50" 48 16500 18             "${history[@]}" --allow-uniform
        mkdir -p "$workdir/early" "$workdir/budget"
        ln -s "$src/models/color-ternary-50" "$workdir/early/color-ternary-50"
        ln -s "$src/models/color-ternary-50" "$workdir/budget/color-ternary-50"
        run_budget min-45 k45p72/000 0 16 17100 14 "$workdir/early"
        ln -s "$src/models/min-45" "$workdir/early/min-45"
        run_budget min-50 k50p48/000 0 16 17200 14 "$workdir/early"
        for config in             'cap1-45 k45p72/000 1 12 17810 16' 'cap1-50 k50p48/000 1 12 17820 16'             'cap2-45 k45p72/000 2 12 17830 16' 'cap2-50 k50p48/000 2 12 17840 16'             'cap4-45 k45p72/000 4 12 17850 18' 'cap4-50 k50p48/000 4 12 17860 18'             'cap6-45 k45p72/000 6 12 17870 18' 'cap6-50 k50p48/000 6 12 17880 18'             'cap5-45 k45p72/000 5 12 17910 18' 'cap3-50 k50p48/000 3 12 17920 18'             'cap7-45 k45p72/000 7 12 17930 18'; do
            read -r name base extra rounds seed seconds <<<"$config"
            run_budget "$name" "$base" "$extra" "$rounds" "$seed" "$seconds" "$workdir/budget"
            ln -s "$src/models/$name" "$workdir/budget/$name"
        done
    else
        run_budget next-cap8-45 k45p72/000 8 32 17990 20 "$src/models"
    fi
fi
