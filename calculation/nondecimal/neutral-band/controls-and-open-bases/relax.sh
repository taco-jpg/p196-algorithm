#!/bin/sh
# relax.sh b g e Kmax  -> accepting-state counts per K for the wire stream (all periods), exact cycles
b=$1; g=$2; e=$3; Kmax=$4; tag=w_${b}_${g}_${e}
python3 -c "
import sys
b,g,e=$b,'$g','$e'
with open('$tag.tbl','w') as f:
    f.write(f'{len(g)} 1\n'+' '.join(g)+'\n')
    for t in range(len(g)): f.write(f'{b-1}\n{e[t]}\n{1-int(e[t])}\n')
"
out="b=$b g=$g e=$e:"
BASE=$b ./kink6b $tag.tbl 3 full ${tag}_3.bin > ${tag}.log 2>/dev/null
out="$out K3 $(grep -o 'acceptingStates=[0-9]*' ${tag}.log | cut -d= -f2)"
for K in $(seq 4 $Kmax); do
  BASE=$b timeout 120 ./kink6b $tag.tbl $K incr ${tag}_$((K-1)).bin ${tag}_$K.bin > ${tag}_K.log 2>/dev/null || { out="$out K$K TIMEOUT"; break; }
  a=$(grep -o 'acceptingStates=[0-9]*' ${tag}_K.log | cut -d= -f2); ex=$(grep -o 'nonlattice=[0-9]*' ${tag}_K.log | cut -d= -f2)
  out="$out K$K $a"; [ "$ex" != "0" ] && out="$out(EXACT$ex)"
  [ "$a" = "0" ] && break
done
echo "$out"
rm -f ${tag}_*.bin
