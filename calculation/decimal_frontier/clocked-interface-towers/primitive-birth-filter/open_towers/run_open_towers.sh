#!/bin/bash
# Run every birth tower that r13c (BirthTowersT16T55) left UNDECIDED, with no time cap.
# Usage: bash run_open_towers.sh <path-to-khr.cpp> [jobs]   (run from this directory; needs g++ or clang++)
# Each tower prints RDIES (dies at level K: no closed L-walk above that birth) or RSURV (stopped by a cap; decides nothing).
# A tower whose kept set stops changing in K is a candidate new decimal head; save its .err and stop it by hand.
set -u
SRC=${1:?path to clocked-interface-towers/primitive-birth-filter/src/khr.cpp}; JOBS=${2:-4}
mkdir -p bin logs
cp "$SRC" bin/khr_prog.cpp
# progress line every 50 levels (stderr); does not change any decision
python3 - <<'EOF'
p='bin/khr_prog.cpp'; s=open(p).read()
old="    keptLast = kept;\n    compact(cur, comp);"
new="    keptLast = kept;\n    if (K % 50 == 0) { fprintf(stderr, \"LVL K=%d n=%zu kept=%zu t=%.1f\\n\", K, cur.n(), kept, now() - t0); fflush(stderr); }\n    compact(cur, comp);"
assert s.count(old) == 1; open(p, 'w').write(s.replace(old, new))
EOF
${CXX:-g++} -O3 -march=native -std=c++17 -pthread bin/khr_prog.cpp -o bin/khr || exit 1
args() {  # runfile name -> "b g d0 L"
  case "$1" in
    L24_*) echo "10 01 8 24";;  L32_*) echo "10 01 8 32";;  L40_*) echo "10 01 8 40";;
    N48_*) echo "10 0001 12 48";;  N60_*) echo "10 0001 12 60";;
    CAP54a_*) echo "10 001010101 9 54";;  CAP56b_*) echo "10 00100101010101 14 56";;
  esac; }
run() { f=$1; n=$(basename "$f" .txt)
  nice -n 10 bin/khr $(args "$n") -runfile "$f" -kmax 1000000 -sec ${SEC:-1e9} -nodecap ${NODECAP:-2000000000} -batch 256 \
    > logs/$n.out 2> logs/$n.err; echo "$n: $(grep -h -E '^(RDIES|RSURV|TSURV)' logs/$n.out | cut -c1-80)"; }
export -f run args
# smallest towers first (L24, then the 0001/root towers, then L32/L40)
ls runfiles/L24_*.txt runfiles/CAP*.txt runfiles/N48_*.txt runfiles/L40_*.txt runfiles/L32_*.txt runfiles/N60_*.txt 2>/dev/null \
  | xargs -P "$JOBS" -I{} bash -c 'run {}' | tee logs/summary.txt
