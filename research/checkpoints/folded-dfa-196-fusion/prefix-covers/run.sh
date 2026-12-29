#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
case "$mode" in
    sat|resume) echo "Synthesis replay directory $workdir";;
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
python3 "$colors/fiber_cliques.py" "$library" "$older" "$shortest" "$workdir/cliques.json" \
    "$shortest" "$older/covers" "$fibers/models" "$letters/models" "$colors/models" >/dev/null
cmp "$colors/cliques.json" "$workdir/cliques.json"
python3 "$budget/audit_budget.py" "$library" "$older" "$fibers" "$letters" "$colors" "$workdir/cliques.json" \
    "$src/edges" "$workdir" "${history[@]}" "${native[@]}" "${lean[@]}"
observed=("$library" "$older" "$fibers" "$letters" "$budget" "$shortest/k50p48/000.json"
    "$workdir/cliques.json" k50p48/000 4)
python3 "$src/audit_observed.py" "${observed[@]}" "$src/observed/events.jsonl" \
    076bb1aac2e194407b4aeaad41f8837fafea8de96948dd2726ced453be95b6f0 "${history[@]}"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    if [[ "$mode" = sat ]]; then
        mkdir "$workdir/edge-71"
        python3 "$budget/budget_cover.py" "$library" "$older" "$fibers" "$letters" "$shortest/k45p72/000.json" \
            "$workdir/cliques.json" k45p72/000 8 "$workdir/quotient" "$solver" "$workdir/edge-71" \
            32 17990 20 "${history[@]}" | tee "$workdir/edge-71.log"
        python3 "$src/congruence_cover.py" "${observed[@]}" "$workdir/quotient" "$solver" "$workdir/cong-66" \
            112 18 18000 128 16 12 "${history[@]}" --wait-for "$workdir/edge-71.log" "$workdir/edge-71"
    else
        python3 "$src/congruence_cover.py" "${observed[@]}" "$workdir/quotient" "$solver" "$workdir/cong-66-resume" \
            200 24 18000 512 16 12 "${history[@]}" \
            --replay-prefix "$src/observed/events.jsonl" --wait-for "$src/edges/models/edge-71.log" "$src/edges/models/edge-71"
    fi
fi
