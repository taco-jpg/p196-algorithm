#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
data="$src/results"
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
        (cd "$root/lean" && "$prover" -o "$work/lean/P196/Foundations/LychrelDigitSums.olean" \
            P196/Foundations/LychrelDigitSums.lean)
    fi
    python3 "$src/make_lean.py" "$data" >PrecedenceObstruction.lean
    cmp PrecedenceObstruction.lean "$src/PrecedenceObstruction.lean.in"
    LEAN_PATH="$object_path" "$prover" PrecedenceObstruction.lean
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
python3 "$src/check.py" base 5 "$data/precedence5.log" "$data/next-prefixes5.txt"
cat "$data/precedence6.log" "$data/precedence6-length.log" > earlier.log
cat earlier.log "$data/precedence6-cover.log" > through-six.log
cat through-six.log "$data/precedence6-cover7.log" > all.log
python3 "$src/check.py" base 6 all.log "$data/next-prefixes6.txt" --resume "$data/resume10.json"
if [[ "$mode" = native ]]; then
    g++ -Os -std=c++20 -Ibase "$parent/euler-refinement/terminal.cpp" -o terminal
    python3 "$src/search.py" base product "$work/terminal" 5 --replay "$data/precedence5.log"
    cmp product/next-prefixes.txt "$data/next-prefixes5.txt"
    python3 "$src/search.py" base product "$work/terminal" 6 --replay "$data/precedence6.log"
    python3 "$src/search.py" base product "$work/terminal" 6 --replay "$data/precedence6-length.log" \
        --extend "$data/precedence6.log" --length-cutoff 6
    python3 "$src/search.py" base product "$work/terminal" 6 --replay "$data/precedence6-cover.log" \
        --extend earlier.log --length-cutoff 6 --pre-isolate
    python3 "$src/search.py" base product "$work/terminal" 6 --replay "$data/precedence6-cover7.log" \
        --extend through-six.log --length-cutoff 7 --pre-isolate
    cmp product/next-prefixes.txt "$data/next-prefixes6.txt"
    python3 "$src/resume.py" base product "$work/terminal" all.log 10 6500000 >resume.json
    cmp resume.json "$data/resume10.json"
    for report in "$data"/trail*.json "$data"/anchored*.json; do
        read -r -a args < <(python3 - "$report" <<'PYARGS'
import json,sys
with open(sys.argv[1]) as f:
    r=json.load(f)
if "alphabet" in r:
    print(r["alphabet"],end=" ")
print(*(r[k] for k in ("terms","depth","order","phase","prefix","suffix","count","seed","cap","width","walk")), "--dive", r.get("dive",0))
PYARGS
)
        case "${report##*/}" in
            anchored*) python3 "$src/anchored.py" base/filter6.dfa "${args[@]}" >computed.json ;;
            *) python3 "$parent/euler-refinement/trails.py" base/filter6.dfa "${args[@]}" >computed.json ;;
        esac
        cmp computed.json "$report"
    done
fi
