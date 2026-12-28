#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
case "$mode" in
    resume|resume-budget|resume-49|sat) echo "Synthesis directory $workdir";;
    quick|native|lean|full) trap 'rm -rf "$workdir"' EXIT;;
    *) echo 'Expected quick, native, lean, full, sat, resume-49, resume-budget or resume' >&2; exit 2;;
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
anchor="$src/../anchored-covers"
mkdir row-history
ln -s "$rows/observed" row-history/rows
ln -s "$anchor/row-continuation" row-history/new-rows
history=("$shortest" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$library/models" "$src/../fifth-state/models" "$workdir/lower" "$older/covers"
    "$fibers/models" "$letters/models" "$colors/models" "$budget/models"
    "$prefix/edges/models" "$rows/edges/models" "$workdir/row-history" "$anchor/models")
export PYTHONPATH="$prefix:$budget"
native=()
shared=()
lean=()
if [[ "$mode" = lean || "$mode" = full ]]; then
    lean=(--lean "$(command -v "${LEAN:-lean}")")
fi
if [[ "$mode" != quick && "$mode" != lean ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    cmp base/filter2.dfa "$src/trie-two/filter2.dfa"
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    g++ -O3 -std=c++20 -Ibase -fPIC -shared "$src/reach.cpp" -o reach.so
    native=(--native "$workdir/quotient")
    shared=(--shared "$workdir/reach.so")
fi
if [[ "$mode" = resume* || "$mode" = sat ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
fi
python3 "$src/archive.py" "$workdir"
extended=("${history[@]}" "$src/models" "$workdir/trie-58" "$workdir/trie-typed" "$workdir/trie-two")
if [[ "$mode" = resume ]]; then
    python3 "$src/guards.py" search "$workdir/trie-pair" "$workdir" "${extended[@]}" \
        "$src/projected/models" "$src/expanded/models" "${native[@]}" --solver "$solver" --additional 32
    exit
fi
extended+=("$workdir/trie-pair")
initial=("$library" "$older" "$fibers" "$letters")
key=k45p72/000
if [[ "$mode" = resume-49 ]]; then
    python3 "$src/guards.py" search "$workdir/sparse-49" "$workdir" "${extended[@]}" \
        "$src/projected/models" "$src/expanded/models" "${native[@]}" --solver "$solver" --additional 32
    exit
fi
if [[ "$mode" = resume-budget ]]; then
    python3 "$src/expanded_budget.py" search "${initial[@]}" "$shortest/$key.json" \
        grown.json "$key" 8 "$workdir/quotient" "$solver" "$workdir/budget-next" \
        16 22501 45 "${extended[@]}" "$src/projected/models" "$src/expanded/models"
    exit
fi
if [[ "$mode" = sat ]]; then
    python3 "$src/projections.py" projections.json
    python3 "$anchor/anchored_budget.py" search "${initial[@]}" "$shortest/$key.json" \
        "$anchor/cliques.json" "$key" 9 "$workdir/quotient" "$solver" "$workdir/anchor-73" \
        16 20205 60 "${history[@]}"
    python3 "$anchor/anchored_budget.py" search "${initial[@]}" "$shortest/$key.json" \
        projections.json "$key" 0 "$workdir/quotient" "$solver" "$workdir/budget-126" \
        16 21901 45 "${extended[@]}"
    for spec in '0 32 22011' '4 16 22101' '9 12 22201'; do
        read -r extra rounds seed <<<"$spec"
        python3 "$src/expanded_budget.py" search "${initial[@]}" "$shortest/$key.json" \
            grown.json "$key" "$extra" "$workdir/quotient" "$solver" "$workdir/expand-$extra" \
            "$rounds" "$seed" 45 "${extended[@]}" "$src/projected/models"
    done
    mkdir saved-153
    ln -s "$src/expanded/models/bound-153" saved-153/bound-153
    for spec in '7 22301' '8 22401'; do
        read -r extra seed <<<"$spec"
        python3 "$src/expanded_budget.py" search "${initial[@]}" "$shortest/$key.json" \
            grown.json "$key" "$extra" "$workdir/quotient" "$solver" "$workdir/expand-$extra" \
            8 "$seed" 45 "${extended[@]}" "$src/projected/models" "$workdir/saved-153"
    done
    exit
fi
python3 "$src/summary.py" "$workdir" >summary.json
cmp summary.json "$src/summary.json"
layers=(next-state.json further.json third.json fourth.json)
if [[ "$mode" = full ]]; then
    python3 "$src/frontier.py" "${layers[@]}" "${shared[@]}"
    for layer in "${layers[@]}"; do cmp "$src/$layer" "$layer"; done
    python3 "$src/revisit.py" revisit.json "${shared[@]}"
    cmp revisit.json "$src/revisit.json"
else
    (cd "$src" && python3 frontier.py "${layers[@]}")
    python3 "$src/revisit.py" "$src/revisit.json"
fi
path="$src/../../../../lean/P196/Automata/Actual196/FoldedDFA"
python3 "$src/generate.py" "$path/FortyFiveStateLowerBound" generated
for f in generated/*.lean; do cmp "$f" "$path/FortySixStateLowerBound/${f##*/}"; done
if [[ ${#shared[@]} -gt 0 ]]; then
    python3 "$src/discover.py" "$workdir/reach.so" reconstruction
    for f in rows trees; do cmp "reconstruction/$f.json" "$src/$f.json"; done
    python3 "$src/capacities.py" capacities.json "${shared[@]}"
    cmp capacities.json "$src/capacities.json"
    python3 "$src/extend.py" extended.json "${shared[@]}"
    cmp extended.json "$src/extended.json"
else
    python3 "$src/extend.py" "$src/extended.json"
fi
python3 "$src/projections.py" projections.json
python3 "$anchor/anchored_budget.py" audit "${initial[@]}" "$colors" \
    "$anchor/cliques.json" "$src" "$workdir" "${history[@]}" "${native[@]}" "${lean[@]}"
seen=("${history[@]}" "$src/models")
for trial in trie-58 trie-typed trie-two trie-pair; do
    python3 "$src/guards.py" replay "$trial" "$workdir" "${seen[@]}" "${native[@]}" "${shared[@]}" >"$trial.log"
    cmp "$src/$trial/results.log" "$trial.log"
    tail -1 "$trial.log"
    seen+=("$workdir/$trial")
done
python3 "$anchor/anchored_budget.py" audit "${initial[@]}" "$colors" \
    projections.json "$src/projected" "$workdir" "${extended[@]}" "${native[@]}" "${lean[@]}"
python3 "$src/expanded_budget.py" audit "${initial[@]}" "$colors" \
    grown.json "$src/expanded" "$workdir" "${extended[@]}" "$src/projected/models" "${native[@]}" "${lean[@]}"
python3 "$src/guards.py" replay "$workdir/sparse-49" "$workdir" "${extended[@]}" \
    "$src/projected/models" "$src/expanded/models" "${native[@]}" "${shared[@]}" >sparse-49.log
cmp "$src/sparse-49/results.log" sparse-49.log
tail -1 sparse-49.log
