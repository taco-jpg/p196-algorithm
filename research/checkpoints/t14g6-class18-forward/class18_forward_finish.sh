#!/bin/bash
set -e
cd /tmp/p196-cross790
source ./env
OUT=/workspace/scratch/2887b1584c99/p196-790-class18
export LEAN_PATH=$OUT:/workspace/scratch/2887b1584c99/p196-790-class16-forward:$LEAN_PATH
export PATH=$(dirname "$LEAN"):$PATH
for M in Class18ForwardComplete FourteenG6Class18Complete; do
 "$LEAN" -j1 -DwarningAsError=true -o "$OUT/$M.olean" "$M.lean" > "$M.compile.txt" 2>&1
 echo "$M compile=0"
done
CHECK=/workspace/scratch/2887b1584c99/rot-checker/.lake/build/bin/lean4checker
for M in Class18ForwardData $(for i in $(seq 0 5 50);do echo Class18ForwardGate$i;done) Class18ForwardComplete FourteenG6Class18Complete;do
 "$CHECK" "$M" > "$M.replay.txt" 2>&1
 echo "$M replay=0"
done
