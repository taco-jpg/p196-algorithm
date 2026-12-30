#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
lean=$(realpath ../../../../lean/P196/Automata/Actual196/FoldedDFA/TransitionActions)
tmp=$(mktemp -d)
echo "Replay directory $tmp"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cat ../P196_Certificate_Search_Round_2.zip.part?? >"$tmp/archive.zip"
cd "$tmp"
echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip' | sha256sum --check -
python3 -m zipfile -e archive.zip base
(cd base && sha256sum -c --quiet SHA256SUMS)
if [ "${1:-quick}" = full ]; then
    for name in identities zero-five stack; do
        g++ -std=c++20 -O3 -Ibase "$src/$name.cpp" -o "$name"
        "./$name" >"$name.log"
        cmp "$name.log" "$src/$name.log"
    done
fi
python3 "$src/generate.py" "$src" made
for module in made/*.lean; do cmp "$module" "$lean/${module##*/}"; done
python3 "$src/check_stack.py" "$src/stack.log" base
echo 'PASS: checked all recorded contradictions and regenerated the Lean data'
