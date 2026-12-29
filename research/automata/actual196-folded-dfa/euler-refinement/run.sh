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
data="$src/results"
if [[ "$mode" = lean ]]; then
    root=$(git -C "$parent" rev-parse --show-toplevel)
    prover=${LEAN:-lean}
    "$prover" --version | grep -F 'version 4.19.0'
    object_path=${P196_LEAN_OBJECTS:-"$work/lean"}
    if [[ -z "${P196_LEAN_OBJECTS:-}" ]]; then
        mkdir -p lean/P196/Foundations
        (cd "$root/lean" && "$prover" -o "$work/lean/P196/Foundations/LychrelDigitSums.olean" \
            P196/Foundations/LychrelDigitSums.lean)
    fi
    python3 "$src/make_lean.py" "$data" >EulerObstruction.lean
    cmp EulerObstruction.lean "$src/EulerObstruction.lean.in"
    LEAN_PATH="$object_path" "$prover" EulerObstruction.lean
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
for phase in 2 3 4; do
    report="$data/dive-phase${phase}pair-6.json"
    saved="$data/witness-phase${phase}.json"
    if [[ "$phase" = 2 ]]; then
        report="$data/dive-phase-6.json"
        saved="$data/witness-phase.json"
    fi
    python3 "$src/check_trail.py" base/filter6.dfa "$report" >witness.json
    cmp witness.json "$saved"
done
full=()
if [[ "$mode" = native ]]; then
    g++ -Os -std=c++20 -Ibase "$src/terminal.cpp" -o terminal
    full=(--native)
    for report in "$data"/trail*-*.json "$data"/dive*-*.json; do
        name=${report##*/}
        level=${name: -6:1}
        read -r -a args < <(python3 - "$report" <<'PYARGS'
import json,sys
with open(sys.argv[1]) as f:
    r=json.load(f)
print(*(r[k] for k in ("terms","depth","order","phase","prefix","suffix","count","seed","cap","width","walk")), "--dive", r.get("dive",0))
PYARGS
)
        python3 "$src/trails.py" "base/filter$level.dfa" "${args[@]}" >computed.json
        cmp computed.json "$report"
    done
fi
for level in 5 6; do
    report="$data/recency$level.log"
    evidence=()
    extended=()
    if [[ "$level" = 6 ]]; then
        evidence=(--evidence "$data/witness-phase.json")
        extended=(--batch 768)
    fi
    python3 "$src/check_recency.py" "$work/base" "$report" "$level" "$data/next-prefixes$level.txt" "${evidence[@]}"
    if [[ "$mode" != quick ]]; then
        python3 "$src/campaign.py" "$work/base" "$work/product" "$work/terminal" "$level" \
            --replay "$report" "${evidence[@]}" "${extended[@]}" "${full[@]}" >recency.log
        cmp recency.log "$report"
        cmp "$work/product/next-prefixes.txt" "$data/next-prefixes$level.txt"
        rm -f "$work/product/table.bin"
    fi
done
