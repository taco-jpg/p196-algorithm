#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
case "$mode" in
    quick|native|discover) trap 'rm -rf "$work"' EXIT;;
    resume) echo "Continuation directory $work";;
    *) echo 'Expected quick, native, discover or resume' >&2; exit 2;;
esac
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$work"
python3 -m zipfile -e "$parent/P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
mkdir rows
ln -s "$parent/row-covers/observed" rows/observed
ln -s "$parent/anchored-covers/row-continuation" rows/continued
python3 "$parent/sixth-state/archive.py" "$work/history"
cat "$parent"/P196_Certificate_Search_Round_2.zip.part?? >archive.zip
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
native=()
shared=()
if [[ "$mode" = quick ]]; then
    python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as package:
    package.extract("filter3.dfa", "base")
PY
else
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$parent/shortest-terminal-paths/quotient.cpp" -o quotient
    g++ -O3 -std=c++20 -Ibase -fPIC -shared "$parent/sixth-state/reach.cpp" -o reach.so
    native=(--native "$work/quotient")
    shared=(--shared "$work/reach.so")
fi
for trial in 49 50 51 hard deep deep-full; do
    python3 "$src/models.py" unpack "$src/trial-$trial" "$work/trial-$trial"
done
python3 "$src/summarize.py" "$work" >summary.json
cmp summary.json "$src/summary.json"
mkdir hard-history
for file in "$work"/trial-49/models/0{00..14}.json; do
    ln -s "$file" "hard-history/${file##*/}"
done
if [[ "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    python3 "$src/deep_cover.py" search "$work/trial-deep-full" "$work" \
        "${native[@]}" --solver "$solver" --history "$work/trial-deep/models" --additional 12
    exit
fi
sixth="$parent/sixth-state"
python3 "$sixth/frontier.py" "$sixth/next-state.json" "$sixth/further.json" \
    "$sixth/third.json" "$sixth/fourth.json"
python3 "$sixth/revisit.py" "$sixth/revisit.json"
python3 "$src/advance.py" "$src/first50.json"
if [[ -s "$src/next50.json" ]]; then
    python3 "$src/advance.py" "$src/next50.json" --offset 40 --count 360
fi
focus='m_la/ijjpee|/qsob|||'
python3 "$src/case_search.py" "$src/weighted.json"
python3 "$src/separations.py" "$src/trial-hard/separations.json" "$focus"
if [[ "$mode" = discover ]]; then
    python3 "$src/case_search.py" branches.json "${shared[@]}"
    cmp branches.json "$src/branches.json"
    python3 "$src/case_search.py" final-branch.json --focus "$focus" --aggressive "${shared[@]}"
    cmp final-branch.json "$src/final-branch.json"
    g++ -O3 -std=c++20 -Ibase -fPIC -shared "$src/weighted.cpp" -o weighted.so
    python3 "$src/case_search.py" weighted.json --shared "$work/weighted.so"
    cmp weighted.json "$src/weighted.json"
    python3 "$src/separations.py" separations.json "$focus" "${shared[@]}"
    cmp separations.json "$src/trial-hard/separations.json"
fi
for trial in 49 50 51 hard; do
    hp=()
    if [[ "$trial" = hard ]]; then
        hp=(--history "$work/hard-history")
    fi
    python3 "$src/search.py" replay "$work/trial-$trial" "$work" "${native[@]}" "${shared[@]}" "${hp[@]}" >"$trial.log"
    if [[ "$trial" = 50 ]]; then
        # A timeout is replayed by reconstructing the exact DIMACS position.
        sed 's/^UNKNOWN /NEXT /' "$src/trial-50/results.log" >50.saved
        cmp 50.saved "$trial.log"
    else
        cmp "$src/trial-$trial/results.log" "$trial.log"
    fi
    tail -1 "$trial.log"
done
for trial in deep deep-full; do
    hp=()
    if [[ "$trial" = deep-full ]]; then
        hp=(--history "$work/trial-deep/models")
    fi
    python3 "$src/deep_cover.py" replay "$work/trial-$trial" "$work" "${native[@]}" "${shared[@]}" "${hp[@]}" >"$trial.log"
    cmp "$src/trial-$trial/results.log" "$trial.log"
    tail -1 "$trial.log"
done
