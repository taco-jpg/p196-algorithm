#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$tmp"
python3 "$src/audit.py" "$src/selected.json" >audit.log
cmp audit.log "$src/audit.log"
if [ "${1:-quick}" = scan ]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -O3 -std=c++20 -fopenmp -Ibase "$src/actions.cpp" -o actions
    export OMP_NUM_THREADS=${OMP_NUM_THREADS:-5}
    ./actions 95 55 >actions95.log
    sha256sum -c "$src/search.sha256"
    python3 "$src/clique.py" actions95.log selected.json
    cmp selected.json "$src/selected.json"
fi
echo 'PASS: selected word-action inequalities checked'
