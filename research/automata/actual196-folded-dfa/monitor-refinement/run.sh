#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
case "$mode" in
    quick|native|lean) trap 'rm -rf "$work"' EXIT;;
    resume) echo "Continuation directory $work";;
    *) echo 'Expected quick, native, lean or resume' >&2; exit 2;;
esac
export PYTHONDONTWRITEBYTECODE=1
cd "$work"
if [[ "$mode" = lean ]]; then
    root=$(git -C "$parent" rev-parse --show-toplevel)
    prover=${LEAN:-lean}
    "$prover" --version | grep -F 'version 4.19.0'
    object_path=${P196_LEAN_OBJECTS:-"$work/lean"}
    if [[ -z "${P196_LEAN_OBJECTS:-}" ]]; then
        mkdir -p lean/P196/Foundations
        (cd "$root/lean" && "$prover" -j 1 -o "$work/lean/P196/Foundations/LychrelDigitSums.olean" \
            P196/Foundations/LychrelDigitSums.lean)
    fi
    cp "$src/WindowObstruction.lean.in" WindowObstruction.lean
    LEAN_PATH="$object_path" "$prover" WindowObstruction.lean
    exit
fi
python3 -m zipfile -e "$parent/P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
mkdir rows prior
ln -s "$parent/row-covers/observed" rows/observed
ln -s "$parent/anchored-covers/row-continuation" rows/continued
python3 "$parent/sixth-state/archive.py" "$work/history"
for trial in 49 50 51 hard deep deep-full; do
    python3 "$parent/congruence-search/models.py" unpack \
        "$parent/congruence-search/trial-$trial" "$work/last-trials/trial-$trial"
done
for i in 0 1 2 3 4; do
    python3 "$parent/congruence-search/models.py" unpack \
        "$parent/trace-refinements/prefix-$i" "$work/prior/prefix-$i"
    cp "$parent/trace-refinements/prefix-$i/results.log" "$work/prior/expected-$i"
done
cat "$parent"/P196_Certificate_Search_Round_2.zip.part?? >archive.zip
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as f:
    for name in ("core.hpp","terminals.hpp","filter4.dfa","filter5.dfa","filter6.dfa",
                 "filter5.refutations","filter6.refutations"):
        f.extract(name,"base")
PY
rm archive.zip
g++ -O3 -std=c++20 -Ibase "$src/edge_suffix.cpp" -o edge_suffix
native=()
full=()
if [[ "$mode" != quick ]]; then
    patch -s -o quotient.cpp "$parent/shortest-terminal-paths/quotient.cpp" "$parent/sparse-products/sparse-index.patch"
    sed 's/min(size_t(8),ordered.size())/min(size_t(60),ordered.size())/' quotient.cpp >quotient-wide.cpp
    g++ -O3 -std=c++20 -Ibase quotient-wide.cpp -o quotient
    native=(--native "$work/quotient")
    full=(--full)
fi
if [[ "$mode" != resume ]]; then
    if [[ "$mode" = native ]]; then
        g++ -O3 -std=c++20 -Ibase "$src/prefix_representatives.cpp" -o representatives
    fi
    for archive in "$src/windows/"*.json.gz; do
        gzip -dc "$archive" >window.json
        if [[ "$mode" = quick ]]; then
            python3 "$src/window_bound.py" base/filter6.dfa wanted "$work/representatives" --evidence window.json
        else
            read -r terms depth minimum limit exact < <(python3 - <<'PYARGS'
import json
with open("window.json") as stream:
    x=json.load(stream)
print(x["terms"],x["depth"],x["minimum"],x.get("limit",48),x.get("exact_length",0))
PYARGS
)
            method=()
            if [[ "$archive" = *mutation* ]]; then method=(--mutate); fi
            python3 "$src/window_bound.py" base/filter6.dfa wanted "$work/representatives" \
                --terms "$terms" --depth "$depth" --minimum "$minimum" --limit "$limit" --exact-length "$exact" \
                "${method[@]}" >computed.json
            cmp window.json computed.json
        fi
    done
    for level in 5 6; do
        trial="$work/suffix$level"
        mkdir "$trial"
        gzip -dc "$src/suffix$level/records.jsonl.gz" >"$trial/records.jsonl"
        python3 "$src/suffix_search.py" replay "$work" "$trial" "$src/suffix$level.json" \
            --native "$work/edge_suffix" "${full[@]}" >"$trial.log"
        cmp "$trial.log" "$src/suffix$level/results.log"
        cmp "$trial/patterns" "$src/suffix$level/next.patterns"
        cat "$trial.log"
        rm -f "$trial/table.bin"
    done
fi
history=()
for case_number in 0 1; do
    trial="$work/case$case_number"
    python3 "$parent/congruence-search/models.py" unpack "$src/case$case_number" "$trial"
    safety=factored
    if [[ "$case_number" = 0 ]]; then safety=eager; fi
    if [[ "$mode" = resume && "$case_number" = "${2:-1}" ]]; then
        python3 "$src/monitor_search.py" search "$work" "$trial" "$case_number" "${native[@]}" \
            --safety "$safety" --rounds "${3:-10}" --seconds "${4:-140}" --seed "${5:-32017}" \
            --solver "${CADICAL:-cadical}" --history "${history[@]}"
        exit
    fi
    rounds=5
    if [[ "$case_number" = 1 ]]; then
        rounds=4
    fi
    python3 "$src/monitor_search.py" replay "$work" "$trial" "$case_number" \
        --safety "$safety" --rounds "$rounds" "${native[@]}" --history "${history[@]}" >"$trial.log"
    sed -E 's/^(UNKNOWN|DUPLICATE|UNSAT) /NEXT /' "$src/case$case_number/results.log" >"$trial.expected"
    cmp "$trial.log" "$trial.expected"
    tail -1 "$trial.log"
    history+=("$trial/models")
done
