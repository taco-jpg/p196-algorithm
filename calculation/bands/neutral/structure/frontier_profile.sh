#!/bin/sh
# Size of the exact layer frontier of cauto_fast (states after layer 1, 2, ...) for single trim patterns of the decimal
# neutral-band streams, with 2 laps (P = 22, 24: the cases of the run book) and with 3 laps (p = 11, P = 33) and 4 laps
# (p = 12, P = 48), the "next candidates" of the old run book.  Result and scope: results/bands/neutral-searches/multiple-lap-resource-limits.md.
# A run that stops with status=noperiod hit its state cap in the next layer; it decides nothing.
# About 7 minutes on one core, at most 6.2 GB.  sec= and rssMB= depend on the machine, the state counts do not.
#   usage: sh frontier_profile.sh            (run from anywhere; builds cauto_fast into $TMPDIR)
set -e
cd "$(dirname "$0")"
BIN="${TMPDIR:-/tmp}/cauto_fast_profile"
g++ -O2 -std=c++17 -o "$BIN" cauto_fast.cpp

rep() { s=""; i=0; while [ "$i" -lt "$2" ]; do s="$s$1"; i=$((i + 1)); done; printf '%s' "$s"; }
run() {   # run <label> <E (one period)> <G (one period)> <laps> <cap> <trim pattern of length laps*p>
  echo "== $1 laps=$4 cap=$5 v=$6"
  "$BIN" 10 "$(rep "$2" "$4")" "$(rep "$3" "$4")" 1 1 -v "$6" -allm -sz -cap "$5" 2>&1 | grep -E '^(detect sizes|DONE)' || true
}

P11E=10100110011; P11G=11100010000
P12E=101010010101; P12G=100010001000

# 2 laps: decided (status=none) in seconds, the frontier settles at a few 10^5 states
run p11 $P11E $P11G 2 30000000 1111000000000000000000
run p11 $P11E $P11G 2 30000000 1010100000010000000000
run p11 $P11E $P11G 2 30000000 1000100001000100000000
run p12 $P12E $P12G 2 30000000 111000000000000000000000
run p12 $P12E $P12G 2 30000000 100100100000000000000000
run p12 $P12E $P12G 2 30000000 100000010000001000000000

# 3 laps of p = 11 (P = 33): 6e7 states reached in layer 3 (two patterns) or passed in layer 6; still growing at the cap
run p11 $P11E $P11G 3 60000000  111111000000000000000000000000000
run p11 $P11E $P11G 3 100000000 110000001000000101000100000000000
run p11 $P11E $P11G 3 100000000 101001000000000100010010000000000

# 4 laps of p = 12 (P = 48): the 3e7 cap is passed in layer 2 (two patterns) or in layer 4 (the first pattern)
run p12 $P12E $P12G 4 30000000 111111000000000000000000000000000000000000000000
run p12 $P12E $P12G 4 30000000 110000000001000001000000000000000100000000000100
run p12 $P12E $P12G 4 30000000 101000100110000000000000000000000010000000000000
