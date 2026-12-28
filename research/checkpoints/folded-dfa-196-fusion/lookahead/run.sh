#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
scratch=$(mktemp -d)
echo "Replay directory $scratch"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=${OMP_NUM_THREADS:-5}
cat ../P196_Certificate_Search_Round_2.zip.part?? > "$scratch/archive.zip"
cd "$scratch"
echo "3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  archive.zip" | sha256sum --check -
python3 -m zipfile -e archive.zip two
(cd two && sha256sum -c --quiet SHA256SUMS)
files=(lazy.out larger.out indexed.out out5 out6 out7)
if [ "${1:-quick}" = full ]; then
   compile() { g++ -std=c++20 -O3 -fopenmp -Itwo "$@"; }
   compile "$src/lazy.cpp" -o lazy
   compile "$src/indexed.cpp" -o indexed
   compile "$src/fast.cpp" -o fast
   compile "$src/fast.cpp" -DFRONT_DEPTH=10 -o long
   ./lazy two/filter6.dfa 600 3 8 >lazy.out 2>lazy.log
   ./lazy two/filter6.dfa 1200 4 11 >larger.out 2>larger.log
   ./indexed two/filter6.dfa 2500 5 13 >indexed.out 2>indexed.log
   ./fast two/filter6.dfa 3600 5 23 >out5 2>log5
   ./fast two/filter6.dfa 3600 6 23 >out6 2>log6
   ./long two/filter6.dfa 5100 7 26 >out7 2>log7
   for f in "${files[@]}" lazy.log larger.log indexed.log;do cmp "$f" "$src/$f";done
fi
cd "$src"
python3 replay.py "$scratch/two/filter6.dfa" "${files[@]}" | tee "$scratch/report.log"
cmp "$scratch/report.log" report.log
