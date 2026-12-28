#!/usr/bin/env bash
# Run from any directory. Writes only under a fresh temporary directory.
set -euo pipefail
cd "$(dirname "$0")"
research_dir=$PWD
out=$(mktemp -d)
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
echo "Replay in $out"
sha256sum -c --quiet SHA256SUMS
cat P196_Certificate_Search_Round_2.zip.part?? > "$out/two.zip"
(cd "$out"; echo '3b6ac11cf241554013735114cce8e34bcb64c01ed8e7a1edf48f2abc1050be54  two.zip'|sha256sum -c -)
python3 -m zipfile -e P196_44_State_Lower_Bound.zip "$out/one"
python3 -m zipfile -e "$out/two.zip" "$out/two"
(cd "$out/one"; sha256sum -c --quiet SHA256SUMS; python3 check44.py; python3 audit.py; python3 maskcheck.py)
(cd "$out/two"; sha256sum -c --quiet SHA256SUMS; python3 summary.py; python3 check_bridge.py; python3 verify.py; python3 interior.py)
cd "$out"
src=$research_dir/round3
mkdir -p runs lean
sed '/^int main(/,$d' "$out/two/learn.cpp" > "$out/two/learner.hpp"
g++ -std=c++20 -O3 -I"$out/two" "$src/basis.cpp" -o basis
for t in 192 289;do
 k=2
 if [ "$t" = 192 ]; then k=3; fi
 xz -dc "$src/runs/long$t.raw.xz" > "runs/long$t.raw"
 ./basis unpack "$k" "runs/long$t.raw" "runs/long$t.dfa"
done
python3 "$src/audit.py" "$out/two" "$out/runs"
python3 "$src/lookahead.py" "$out/two/filter6.dfa" >lookahead.log
cmp lookahead.log "$src/lookahead.log"
python3 "$src/separate.py"
cmp lean/Separation.lean "$research_dir/../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Separation.lean"
g++ -std=c++20 -O3 -I"$out/two" "$src/pumps.cpp" -o pumps
./pumps >pumps.out 2>pumps.log
cmp pumps.out "$src/pumps.out"
cmp pumps.log "$src/pumps.log"
python3 "$src/generate.py" >chosen.log
cmp chosen.log "$src/chosen.log"
sed 's/^import NoReturn$/import P196.Automata.Actual196.FoldedDFA.ForcedTransitionCollisions.NoReturn/' lean/Letters.lean > Letters.active
cmp Letters.active "$research_dir/../../../lean/P196/Automata/Actual196/FoldedDFA/ForcedTransitionCollisions/Letters.lean"
if [ "${1:-}" = full ]; then
 (cd two; bash build.sh)
 for t in 192 289;do
   if [ "$t" = 192 ]; then opts="192 64 108 200 4 60617"; k=3; else opts="289 195 124 240 4 6307"; k=2;fi
   two/bin/learn $opts "trial$t" "$k" 2>"trial$t.log"
   two/bin/decide "trial$t"
   two/bin/back "trial$t"
   cmp "runs/long$t.dfa" "trial$t.dfa"
   for ext in log hits cofinal refutations; do cmp "$src/runs/long$t.$ext" "trial$t.$ext";done
 done
 mkdir -p fits cascade
 (cd "$src"; bash factors.sh "$out/two" "$out/fits")
 bash "$src/cascade.sh" "$out/two" "$out/cascade"
 for file in fits/*.log cascade/*.log; do cmp "$file" "$src/$file";done
 g++ -std=c++20 -O3 -I"$out/two" "$src/deeper.cpp" -o deeper
 ./deeper two/filter6.dfa >deeper.log
 cmp deeper.log "$src/deeper.log"
 python3 "$src/context.py" >context.out
 cmp context.out "$src/context.out"
fi
echo 'PASS decimal 196 search replay'
