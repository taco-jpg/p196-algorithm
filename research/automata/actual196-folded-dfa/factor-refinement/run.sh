#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
case "$mode" in quick|tables|native|lean) ;; *) exit 2;; esac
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
    python3 "$src/make_lean.py" "$src/results" >FactorObstruction.lean
    cmp FactorObstruction.lean "$src/FactorObstruction.lean.in"
    LEAN_PATH="$object_path" "$prover" -j 1 FactorObstruction.lean
    exit
fi
cat "$parent"/P196_Certificate_Search_Round_2.zip.part?? >archive.zip
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as f:
    for name in ("core.hpp","terminals.hpp","filter5.dfa","filter6.dfa",
                 "filter5.refutations","filter6.refutations"):
        f.extract(name,"base")
PY
rm archive.zip
data="$src/results"
python3 "$src/check_exchange.py" "$work/base" "$data"/x*.log >exchange-summary.json
cmp exchange-summary.json "$data/exchange-summary.json"
python3 "$src/check_chain.py" base/filter6.dfa "$data/closure-wide2-6.json" >witness2.json
cmp witness2.json "$data/witness2.json"
python3 "$src/check_chain.py" base/filter6.dfa "$data/closure-parity2-6.json" >witness-phase.json
cmp witness-phase.json "$data/witness-phase.json"
full=()
if [[ "$mode" = native ]]; then
    g++ -O3 -std=c++20 -Ibase "$src/ordered.cpp" -o ordered
    full=(--native)
    for report in "$data"/x*.log; do
        name=${report##*/}
        level=${name: -5:1}
        read -r terms depth span order parity _ <"$report"
        python3 "$src/exchange.py" "base/filter$level.dfa" "$terms" "$depth" "$span" "$order" "$parity" >exchange.log
        cmp exchange.log "$report"
    done
    for report in "$data"/closure*.json; do
        name=${report##*/}
        level=${name: -6:1}
        read -r -a args < <(python3 - "$report" <<'PYARGS'
import json,sys
with open(sys.argv[1]) as f:
    r=json.load(f)
print(*(int(r[k]) for k in ("terms","depth","span","order","parity","prefix","suffix","cap","width")))
PYARGS
)
        python3 "$src/closure_search.py" "base/filter$level.dfa" "${args[@]}" >closure.json
        cmp closure.json "$report"
    done
fi
for level in 5 6; do
    report="$data/order$level.log"
    python3 "$src/check_ordered.py" "$work/base" "$report" "$level" "$data/next-prefixes$level.txt"
    if [[ "$mode" != quick ]]; then
        from=999999
        if [[ "$level" = 6 ]]; then from=12; fi
        python3 "$src/ordered_search.py" "$work/base" "$work/product" "$work/ordered" "$level" \
            --replay "$report" --screen-from "$from" "${full[@]}" >ordered.log
        cmp ordered.log "$report"
        cmp "$work/product/next-prefixes.txt" "$data/next-prefixes$level.txt"
        rm -f "$work/product/table.bin"
    fi
done
