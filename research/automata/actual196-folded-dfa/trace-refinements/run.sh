#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
parent=$(dirname "$src")
mode=${1:-quick}
work=$(mktemp -d)
case "$mode" in
    quick|native) trap 'rm -rf "$work"' EXIT;;
    resume) echo "Continuation directory $work";;
    *) echo 'Expected quick, native or resume' >&2; exit 2;;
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
python3 - <<'PY'
import zipfile
with zipfile.ZipFile("archive.zip") as f:
    for name in ("core.hpp","terminals.hpp","filter5.dfa","filter6.dfa",
                 "filter5.refutations","filter6.refutations"):
        f.extract(name,"base")
PY
g++ -O3 -std=c++20 -Ibase "$src/residue.cpp" -o residue
if [[ "$mode" != quick ]]; then
    patch -s -o quotient.cpp "$parent/shortest-terminal-paths/quotient.cpp" "$parent/sparse-products/sparse-index.patch"
    sed 's/min(size_t(8),ordered.size())/min(size_t(60),ordered.size())/' quotient.cpp >quotient-wide.cpp
    g++ -O3 -std=c++20 -Ibase quotient.cpp -o quotient
    g++ -O3 -std=c++20 -Ibase quotient-wide.cpp -o quotient-wide
fi
if [[ "$mode" = resume ]]; then
    patch -s -o longer.cpp "$parent/sixth-state/reach.cpp" "$parent/sparse-products/longer-reach.patch"
    g++ -O3 -std=c++20 -Ibase -fPIC -shared longer.cpp -o longer.so
fi
for trial in residue5 residue6 overlay5 overlay6 batch6 length6 length-batch6; do
    earlier=()
    case "$trial" in
        overlay5) earlier=("$src/residue5/records.jsonl");;
        overlay6) earlier=("$src/residue6/records.jsonl");;
        batch6|length6) earlier=("$src"/{residue6,overlay6}/records.jsonl);;
        length-batch6) earlier=("$src"/{residue6,overlay6,batch6,length6}/records.jsonl);;
    esac
    if [[ "$mode" = resume ]]; then
        continue
    fi
    native=()
    if [[ "$mode" = native ]]; then
        native=(--native)
    fi
    python3 "$src/residue.py" replay "$src/$trial/config.json" "$src/$trial/records.jsonl" \
        "$work/binary" "$work/base" "$work/residue" "${native[@]}" --history "${earlier[@]}" >"$trial.log"
    cmp "$trial.log" "$src/$trial/records.jsonl"
    echo "Replayed $trial"
done
rm -rf "$work/binary"
history=()
for i in 0 1 2 3 4; do
    trial="$work/prefix-$i"
    python3 "$parent/congruence-search/models.py" unpack "$src/prefix-$i" "$trial"
    earlier=()
    if (( i >= 2 )); then
        earlier=("${history[@]}")
    fi
    history+=("$trial/models")
    native=()
    if [[ "$mode" != quick ]]; then
        engine=quotient
        if (( i >= 2 )); then
            engine=quotient-wide
        fi
        native=(--native "$work/$engine")
    fi
    if [[ "$mode" = resume && "$i" = "${2:-2}" ]]; then
        python3 "$src/prefix_sat.py" search "$work" "$trial" "${native[@]}" \
            --shared "$work/longer.so" --solver "${CADICAL:-cadical}" --additional "${3:-8}" \
            --seconds "${4:-90}" --history "${earlier[@]}"
        exit
    fi
    python3 "$src/prefix_sat.py" replay "$work" "$trial" "${native[@]}" --history "${earlier[@]}" >"$trial.log"
    sed -E 's/^(UNKNOWN|DUPLICATE|UNSAT) /NEXT /' "$src/prefix-$i/results.log" >"$trial.expected"
    cmp "$trial.log" "$trial.expected"
    printf 'Prefix group %s ' "$i"
    tail -1 "$trial.log"
done
python3 "$src/summary.py" >"$work/summary.json"
cmp "$work/summary.json" "$src/summary.json"
