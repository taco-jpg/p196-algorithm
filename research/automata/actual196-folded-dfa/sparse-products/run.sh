#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
case "$mode" in
    quick|native) trap 'rm -rf "$work"' EXIT;;
    resume|cases-next) echo "Continuation directory $work";;
    *) echo 'Expected quick, native, resume or cases-next' >&2; exit 2;;
esac
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$work"
python3 -m zipfile -e "$parent/P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
mkdir rows
ln -s "$parent/row-covers/observed" rows/observed
ln -s "$parent/anchored-covers/row-continuation" rows/continued
python3 "$parent/sixth-state/archive.py" "$work/history"
for trial in 49 50 51 hard deep deep-full; do
    python3 "$parent/congruence-search/models.py" unpack \
        "$parent/congruence-search/trial-$trial" "$work/last-trials/trial-$trial"
done
cat "$parent"/P196_Certificate_Search_Round_2.zip.part?? >archive.zip
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
native=()
shared=()
if [[ "$mode" = quick ]]; then
    python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as f:
    for name in ("filter4.dfa","filter5.dfa"):
        f.extract(name,"base")
PY
else
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    patch -s -o quotient.cpp "$parent/shortest-terminal-paths/quotient.cpp" "$src/sparse-index.patch"
    g++ -O3 -std=c++20 -Ibase quotient.cpp -o quotient
    g++ -O3 -std=c++20 -Ibase -fPIC -shared "$parent/sixth-state/reach.cpp" -o reach.so
    native=(--native "$work/quotient")
    shared=(--shared "$work/reach.so")
fi
if [[ "$mode" = cases-next ]]; then
    patch -s -o longer.cpp "$parent/sixth-state/reach.cpp" "$src/longer-reach.patch"
    g++ -O3 -std=c++20 -Ibase -fPIC -shared longer.cpp -o longer.so
    prior=("$src/cases.json.xz" "$src/retry.json.xz")
    for pass in longer congruence targeted; do
        if [[ -s "$src/$pass.json.xz" ]]; then
            prior+=("$src/$pass.json.xz")
        fi
    done
    python3 "$src/congruence_cases.py" "$work/next-cases.json.xz" "${prior[@]}" \
        --shared "$work/longer.so" --last 380 --pool "$src/extra-pool.json" \
        --budget 45000 --jobs 3
    exit
fi
if [[ "$mode" != resume ]]; then
    sixth="$parent/sixth-state"
    python3 "$sixth/frontier.py" "$sixth/next-state.json" "$sixth/further.json" \
        "$sixth/third.json" "$sixth/fourth.json"
    python3 "$src/cases.py" "$src/cases.json.xz"
    if [[ -s "$src/retry.json.xz" ]]; then
        python3 "$src/cases.py" "$src/retry.json.xz" --resume "$src/cases.json.xz"
    fi
    if [[ -s "$src/retry-first.json.xz" ]]; then
        python3 "$src/cases.py" "$src/retry-first.json.xz" --resume "$src/cases.json.xz" --count 16
    fi
    if [[ -s "$src/capped190.json.xz" ]]; then
        python3 "$src/cases.py" "$src/capped190.json.xz" --resume "$src/cases.json.xz"
    fi
    if [[ -s "$src/congruence-next.json.xz" ]]; then
        python3 "$src/congruence_cases.py" "$src/congruence-next.json.xz" \
            "$src/cases.json.xz" "$src/congruence-early.json.xz" --count 45
    fi
    if [[ -s "$src/bounded.json.xz" ]]; then
        python3 "$src/cases.py" "$src/bounded.json.xz" --resume "$src/cases.json.xz" --last 380
    fi
    if [[ -s "$src/congruence-early.json.xz" ]]; then
        python3 "$src/congruence_cases.py" "$src/congruence-early.json.xz" "$src/cases.json.xz" --count 12
    fi
    if [[ -s "$src/longer.json.xz" ]]; then
        python3 "$src/cases.py" "$src/longer.json.xz" --resume "$src/cases.json.xz" \
            --resume "$src/retry.json.xz" --last 380
    fi
    if [[ -s "$src/congruence.json.xz" ]]; then
        python3 "$src/congruence_cases.py" "$src/congruence.json.xz" \
            "$src/cases.json.xz" "$src/retry.json.xz"
    fi
    if [[ -s "$src/targeted.json.xz" ]]; then
        python3 "$src/congruence_cases.py" "$src/targeted.json.xz" \
            "$src/cases.json.xz" "$src/retry.json.xz" --count 8 --last 380
    fi
    python3 "$src/count.py" >coverage.json
    cmp coverage.json "$src/coverage.json"
fi
for trial in 4 5 5-adaptive; do
    path="$work/next-trial-$trial"
    python3 "$src/transport.py" unpack "$src/trial-$trial" "$path"
    prior=()
    if [[ "$trial" = 5-adaptive ]]; then
        prior=(--history "$work/next-trial-5/models")
    fi
    if [[ "$mode" = resume ]]; then
        if [[ "$trial" = 4 ]]; then
            continue
        fi
        if [[ "$trial" = 5-adaptive ]]; then
            solver=$(command -v "${CADICAL:-cadical}")
            python3 "$src/filter_refinement.py" search "$path" "$work" --restore \
                "${prior[@]}" "${native[@]}" --solver "$solver" --additional 8
            exit
        fi
    fi
    python3 "$src/filter_refinement.py" replay "$path" "$work" --restore \
        "${prior[@]}" "${native[@]}" "${shared[@]}" >"$trial.log"
    sed -E 's/^(UNKNOWN|UNSAT) /NEXT /' "$src/trial-$trial/results.log" >"$trial.expected"
    cmp "$trial.log" "$trial.expected"
    if [[ -f "$src/trial-$trial/proof.lrat.xz" ]]; then
        cp "$parent/parity-covers/VerifyLRAT.lean.in" VerifyLRAT.lean
        xz --decompress --stdout "$src/trial-$trial/proof.lrat.xz" >proof.lrat
        python3 "$parent/parity-covers/check_rup.py" "$path/next.cnf" proof.lrat
        "${LEAN:-lean}" --run VerifyLRAT.lean "$path/next.cnf" proof.lrat
    fi
    tail -1 "$trial.log"
done
python3 "$src/count.py" "$work" >summary.json
cmp summary.json "$src/summary.json"
