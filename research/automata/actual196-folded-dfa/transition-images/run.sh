#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
lean=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/TransitionImages)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$tmp"
python3 "$src/generate.py" "$src/selected.json" made
for module in made/*.lean; do cmp "$module" "$lean/${module##*/}"; done
if [ "${1:-quick}" = scan ]; then
    cat "$src"/../P196_Certificate_Search_Round_2.zip.part?? >archive.zip
    echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
    python3 -m zipfile -e archive.zip base
    (cd base && sha256sum -c --quiet SHA256SUMS)
    g++ -std=c++20 -O3 -fopenmp -Ibase "$src/rank.cpp" -o rank
    python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
    (cd lower && sha256sum -c --quiet SHA256SUMS)
    export OMP_NUM_THREADS=${OMP_NUM_THREADS:-5}
    ./rank 95 8 66 lower/anchors.txt >rank95.log
    ./rank 190 9 70 lower/anchors.txt >rank190.log
    sha256sum -c "$src/search.sha256"
    python3 "$src/cliques.py" rank95.log cliques95.json
    python3 "$src/cliques.py" rank190.log cliques190.json
    python3 - <<'PY'
from pathlib import Path
import json
a,b=(json.loads(Path(f'cliques{t}.json').read_text()) for t in (95,190))
def score(row):
    return -len(row['clique']),max(h[0] for h in row['witnesses'])
out=[min((r,s),key=score) for r,s in zip(a,b,strict=True)]
Path('selected.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
PY
    cmp selected.json "$src/selected.json"
fi
if [ "${1:-quick}" = sat ]; then
    export CADICAL=${CADICAL:-cadical}
    python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
    (cd lower && sha256sum -c --quiet SHA256SUMS)
    for n in 45 48 56; do
        python3 "$src/rank_synthesis.py" lower "$src/../power-refinement" "$src/../fifth-state" "$src/selected.json" "$tmp/k$n" "$n" 5 55 "$((10400+n))" 40 48
    done
fi
if [ ! -f lower/anchors.txt ]; then
    python3 -m zipfile -e "$src/../P196_44_State_Lower_Bound.zip" lower
    (cd lower && sha256sum -c --quiet SHA256SUMS)
fi
python3 "$src/audit.py" "$src/models" "$src/selected.json" lower \
    "$src/../power-refinement/models" "$src/../fifth-state/models" >audit.log
cmp audit.log "$src/models/audit.log"
echo 'PASS: image witnesses and candidate failures reproduced'
