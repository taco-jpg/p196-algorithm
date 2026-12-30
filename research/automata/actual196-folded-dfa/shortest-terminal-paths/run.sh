#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
temp_dir=$(mktemp -d)
mode=${1:-quick}
if [[ "$mode" = sat || "$mode" = resume ]]; then
    echo "Synthesis replay directory $temp_dir"
else
    trap 'rm -rf "$temp_dir"' EXIT
fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$temp_dir"
python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
(cd lower && sha256sum -c --quiet SHA256SUMS)
if [[ "$mode" != quick ]]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -Ibase "$src/quotient.cpp" -o quotient
    python3 "$src/audit_quotient.py" "$src/models" lower "$temp_dir/quotient" >audit.log
else
    python3 "$src/audit_quotient.py" "$src/models" lower >audit.log
fi
cmp audit.log "$src/models/audit.log"
cat audit.log
if [[ "$mode" = sat || "$mode" = resume ]]; then
    export CADICAL
    CADICAL=$(command -v "${CADICAL:-cadical}")
    trial() {
        local n=$1 positives=$2 highest_index=$3 isolate=$4 seed_offset=$5
        shift 5
        python3 "$src/synthesis.py" lower "$src/../power-refinement" \
            "$src/../fifth-state" "$src/../transition-images" "$src/../terminal-saturation" \
            "$temp_dir/quotient" "$temp_dir/k${n}p$positives" \
            "$n" 4 43 "$((12400+n+positives+seed_offset))" 28 "$positives" "$highest_index" "$isolate" 0 "$@"
    }
    if [[ "$mode" = sat ]]; then
        for n in 45 50 60; do trial "$n" 48 125 0 0; done
        for n in 45 52 64; do trial "$n" 72 0 1 0; done
    else
        trial 45 96 0 1 100 --resume-quotient "$src/models"
    fi
fi
