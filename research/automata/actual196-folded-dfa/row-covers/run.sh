#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
case "$mode" in
    sat|resume|resume-edge) echo "Synthesis replay directory $workdir";;
    quick|native|lean) trap 'rm -rf "$workdir"' EXIT;;
    *) echo 'Expected quick, native, lean, sat, resume or resume-edge' >&2; exit 2;;
esac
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
budget="$src/../budget-covers"
prefix="$src/../prefix-covers"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$library/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers"
    "$fibers/models" "$letters/models" "$colors/models" "$budget/models")
native=()
lean=()
if [[ "$mode" = lean ]]; then lean=(--lean "$(command -v "${LEAN:-lean}")"); fi
if [[ "$mode" = native || "$mode" = sat || "$mode" = resume || "$mode" = resume-edge ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    native=(--native "$workdir/quotient")
fi
python3 "$colors/fiber_cliques.py" "$library" "$older" "$shortest" "$workdir/cliques.json" \
    "$shortest" "$older/covers" "$fibers/models" "$letters/models" "$colors/models" >/dev/null
cmp "$colors/cliques.json" "$workdir/cliques.json"
edge_history=("${history[@]}" "$prefix/edges/models")
python3 "$budget/audit_budget.py" "$library" "$older" "$fibers" "$letters" "$colors" "$workdir/cliques.json" \
    "$src/edges" "$workdir" "${edge_history[@]}" "${native[@]}" "${lean[@]}"
export PYTHONPATH="$prefix:$budget"
observed=("$library" "$older" "$fibers" "$letters" "$budget" "$shortest/k50p48/000.json"
    "$workdir/cliques.json" k50p48/000 4 "$prefix/observed/events.jsonl")
python3 "$src/audit_rows.py" "${observed[@]}" "$src/observed" "$workdir" \
    "${history[@]}" --known "$prefix/edges/models/edge-71" "$src/edges/models/edge-72" \
    "${native[@]}" "${lean[@]}"
if [[ "$mode" = sat || "$mode" = resume || "$mode" = resume-edge ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    if [[ "$mode" = sat ]]; then
        python3 "$budget/budget_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/k45p72/000.json" \
            "$workdir/cliques.json" k45p72/000 9 "$workdir/quotient" "$solver" "$workdir/edge-72" \
            64 18920 24 "${edge_history[@]}" | tee "$workdir/edge-72.log"
        python3 "$src/lazy_rows.py" "${observed[@]}" "$workdir/quotient" "$solver" "$workdir/rows-66" \
            48 22 19060 10 "${history[@]}" --known "$prefix/edges/models/edge-71" \
            --wait-for "$workdir/edge-72.log" "$workdir/edge-72"
    elif [[ "$mode" = resume-edge ]]; then
        python3 "$budget/budget_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/k45p72/000.json" \
            "$workdir/cliques.json" k45p72/000 9 "$workdir/quotient" "$solver" "$workdir/edge-72-resume" \
            32 19470 90 "${edge_history[@]}" "$src/edges/models"
    else
        python3 "$src/lazy_rows.py" "${observed[@]}" "$workdir/quotient" "$solver" "$workdir/rows-resume" \
            64 40 19400 20 "${history[@]}" --known "$prefix/edges/models/edge-71" "$src/edges/models/edge-72" \
            --resume-from "$src/observed"
    fi
fi
