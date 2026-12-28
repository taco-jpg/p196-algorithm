#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
case "$mode" in quick|native|lean) ;; *) exit 2;; esac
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
    cp "$src/InteriorObstruction.lean.in" InteriorObstruction.lean
    LEAN_PATH="$object_path" "$prover" InteriorObstruction.lean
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
g++ -O3 -std=c++20 -Ibase "$src/sticky.cpp" -o tagged
python3 "$src/check_interior.py" "$work/base" "$src/results/"{cycle5,short-loop6,swap6}.log >summary.json
cmp summary.json "$src/results/summary.json"
full=()
if [[ "$mode" = native ]]; then
    g++ -O3 -std=c++20 -Ibase "$src/interior.cpp" -o interior
    for name in cycle5 short-loop6 swap6; do
        report="$src/results/$name.log"
        read -r terms depth span method _ <"$report"
        "$work/interior" "$work/base/filter${name: -1}.dfa" "$terms" "$depth" "$span" "$method" >orbit.log
        cmp orbit.log "$report"
    done
    full=(--native)
fi
for name in sticky5 sticky5-target sticky6 ordered6; do
    level=6
    extras=()
    case "$name" in
        sticky5) level=5;;
        sticky5-target) level=5; extras=(--prior "$src/results/sticky5.log");;
        ordered6) extras=(--order "$src/results/short-loop6.log");;
    esac
    python3 "$src/sticky_search.py" "$work" "$work/tagged-trial" "$work/tagged" "$level" \
        --replay "$src/results/$name.log" "${extras[@]}" "${full[@]}" >checked.log
    cmp checked.log "$src/results/$name.log"
    rm -f "$work/tagged-trial/table.bin"
    echo "Replayed $name"
done
