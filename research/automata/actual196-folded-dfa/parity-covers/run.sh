#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
mode=${1:-quick}
workdir=$(mktemp -d)
if [[ "$mode" = sat || "$mode" = resume ]]; then
    echo "Synthesis replay directory $workdir"
else
    trap 'rm -rf "$workdir"' EXIT
fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$workdir"
python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
prior="$src/../shortest-terminal-paths/models"
history=("$prior" "$src/../terminal-saturation/models" "$src/../transition-images/models"
    "$src/../power-refinement/models" "$src/../fifth-state/models" "$workdir/lower")
if [[ "$mode" != quick ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/../shortest-terminal-paths/quotient.cpp" -o quotient
    native=(--native "$workdir/quotient")
else
    native=()
fi
python3 "$src/audit_lift.py" "$src/../power-refinement" "$prior" "${history[@]}" "${native[@]}"
cp "$src/VerifyLRAT.lean.in" VerifyLRAT.lean
lean --run VerifyLRAT.lean "$src/covers/a/exhausted.cnf" "$src/covers/a/exhausted.lrat"
if [[ "$mode" = sat || "$mode" = resume ]]; then
    solver=$(command -v "${CADICAL:-cadical}")
    trial() {
        local name=$1 parent=$2 bits=$3 rounds=$4 seed=$5
        shift 5
        python3 "$src/lift.py" "$src/../power-refinement" "$prior/$parent.json" \
            "$workdir/quotient" "$solver" "$workdir/$name" "$bits" "$rounds" "$seed" 12 \
            "${history[@]}" "$@"
    }
    if [[ "$mode" = sat ]]; then
        trial a k45p72/000 1 24 13100
        trial b k50p48/000 1 30 13200
        trial c k45p72/000 2 28 13300
        trial d k52p72/001 1 40 13400
        CADICAL="$solver" python3 "$src/../shortest-terminal-paths/synthesis.py" \
            lower "$src/../power-refinement" "$src/../fifth-state" "$src/../transition-images" \
            "$src/../terminal-saturation" "$workdir/quotient" "$workdir/k45p96" \
            45 4 43 12641 28 96 0 1 0 --resume-quotient "$prior"
    else
        trial next k52p72/001 2 60 13500 "$src/covers"
    fi
fi
