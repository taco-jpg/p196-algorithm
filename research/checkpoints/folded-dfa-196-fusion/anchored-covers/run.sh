#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
case "$mode" in
    sat|resume) echo "Synthesis directory $workdir";;
    quick|native|lean) trap 'rm -rf "$workdir"' EXIT;;
    *) echo 'Expected quick, native, lean, sat or resume' >&2; exit 2;;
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
rows="$src/../row-covers"
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$library/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers"
    "$fibers/models" "$letters/models" "$colors/models" "$budget/models")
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
mkdir "$workdir/row-history"
ln -s "$rows/observed" "$workdir/row-history/rows"
edge_history=("${history[@]}" "$prefix/edges/models" "$rows/edges/models" "$workdir/row-history")
python3 "$colors/fiber_cliques.py" "$library" "$older" "$shortest" "$workdir/cliques.json" \
    "$shortest" "$older/covers" "$fibers/models" "$letters/models" "$colors/models" \
    "$budget/models" "$prefix/edges/models" "$rows/edges/models" "$workdir/row-history"
cmp "$src/cliques.json" "$workdir/cliques.json"
export PYTHONPATH="$prefix:$budget"
python3 "$src/anchored_budget.py" audit "$library" "$older" "$fibers" "$letters" "$colors" \
    "$workdir/cliques.json" "$src" "$workdir" "${edge_history[@]}" "${native[@]}" "${lean[@]}"

mkdir "$workdir/combined"
ln -s "$src/row-continuation/trial.json" "$workdir/combined/trial.json"
cat "$rows/observed/events.jsonl" "$src/row-continuation/events.jsonl" >"$workdir/combined/events.jsonl"
for f in "$rows/observed"/[0-9]*.json "$rows/observed"/[0-9]*.quotient \
    "$src"/row-continuation/[0-9]*.json "$src"/row-continuation/[0-9]*.quotient; do
    ln -s "$f" "$workdir/combined/$(basename "$f")"
done
observed=("$library" "$older" "$fibers" "$letters" "$budget" "$shortest/k50p48/000.json"
    "$colors/cliques.json" k50p48/000 4 "$prefix/observed/events.jsonl")
known=("$prefix/edges/models/edge-71" "$rows/edges/models/edge-72")
python3 "$rows/audit_rows.py" "${observed[@]}" "$workdir/combined" "$workdir" \
    "${history[@]}" --known "${known[@]}" "${native[@]}" "${lean[@]}"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    if [[ "$mode" = sat ]]; then
        python3 "$src/anchored_budget.py" search "$library" "$older" "$fibers" "$letters" \
            "$shortest/k45p72/000.json" "$workdir/cliques.json" k45p72/000 8 "$workdir/quotient" \
            "$solver" "$workdir/anchor-72" 16 20105 28 "${edge_history[@]}"
        python3 "$rows/lazy_rows.py" "${observed[@]}" "$workdir/quotient" "$solver" "$workdir/row-66" \
            18 30 20011 20 "${history[@]}" --known "${known[@]}" --resume-from "$rows/observed"
    else
        ln -s "$src/row-continuation" "$workdir/row-history/new-rows"
        python3 "$src/anchored_budget.py" search "$library" "$older" "$fibers" "$letters" \
            "$shortest/k45p72/000.json" "$workdir/cliques.json" k45p72/000 9 "$workdir/quotient" \
            "$solver" "$workdir/anchor-73" 16 20205 60 "${edge_history[@]}" "$src/models"
    fi
fi
