#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
data="$src/results"
parent=$(dirname "$src")
prior="$parent/precedence-refinement/results"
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
        (cd "$root/lean" && "$prover" -o "$work/lean/P196/Foundations/LychrelDigitSums.olean" \
            P196/Foundations/LychrelDigitSums.lean)
    fi
    cp "$src/DeadOutput.lean.in" DeadOutput.lean
    "$prover" DeadOutput.lean
    python3 "$src/make_lean.py" "$data" > CompactObstruction.lean
    cmp CompactObstruction.lean "$src/CompactObstruction.lean.in"
    LEAN_PATH="$object_path" "$prover" CompactObstruction.lean
    exit
fi
cat "$parent"/P196_Certificate_Search_Round_2.zip.part?? > archive.zip
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as f:
    for name in ("core.hpp","terminals.hpp","filter6.dfa","filter6.refutations"):
        f.extract(name,"base")
PY
rm archive.zip
cat "$prior/precedence6.log" "$prior/precedence6-length.log" \
    "$prior/precedence6-cover.log" "$prior/precedence6-cover7.log" > prior.log
python3 "$src/check_replay.py" base prior.log "$data"
if [[ "$mode" = native ]]; then
    for test in exact quotient; do
        flags=()
        if [[ "$test" = quotient ]]; then flags=(-DP196_PRUNE_OUTPUT); fi
        g++ -O3 -std=c++20 "${flags[@]}" -Ibase "$src/compare.cpp" -o compare
        for seed in 196 197 198 199 200 201; do ./compare "$seed"; done > compared.txt
        cmp compared.txt "$data/compared-$test.txt"
    done
    g++ -O3 -std=c++20 -DP196_PRUNE_OUTPUT -Ibase -include "$src/compact.hpp" \
        "$parent/euler-refinement/terminal.cpp" -o terminal
    g++ -O3 -std=c++20 "$src/emit_reset.cpp" -o emit-reset
    for round in 10 11; do
        python3 "$parent/precedence-refinement/resume.py" base product "$work/terminal" prior.log \
            "$round" 12000000 > found.json
        cmp found.json "$data/prior-$round.json"
    done
    python3 "$src/search_resets.py" base product "$work/terminal" "$work/emit-reset" \
        --replay "$data/reset.log" > fresh.log
    cmp fresh.log "$data/reset.log"
    cmp product/next-prefixes.txt "$data/next-prefixes.txt"
    for round in 0 1; do
        python3 "$src/resume_reset.py" base product "$work/terminal" "$work/emit-reset" \
            "$data/reset.log" "$round" 4000000 --prior-hints "$data"
    done > hinted.log
    cmp hinted.log "$data/reset-hinted.log"
fi
