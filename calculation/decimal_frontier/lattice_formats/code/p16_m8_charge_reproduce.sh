#!/usr/bin/env bash
# Conserved mod-9 / mod-3 cut-state charge of every primitive self-mirror cycle of the decimal g=(01)^8
# 16-step row map (spatial period m=8; exact functional graph, no state cap), with the m=4 control and an
# independent pure-Python check of all 552 cycles.
set -euo pipefail
CODE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:-/tmp/p196-p16-m8-charge}"
mkdir -p "$OUT"
cd "$OUT"
for m in 4 8; do
    g++ -O3 -std=c++17 -DLAT_M="$m" "$CODE/p16_m8_charge.cpp" -o "charge$m"
    nice -n 15 "./charge$m" "charge$m.txt" "reps$m.txt" > "charge$m.log" 2> "charge$m.progress"
    # independent carry solver (fixed point, no anchor cell) re-derives every period, cut state and charge
    python3 -I "$CODE/p16_m8_charge_check.py" "reps$m.txt" "$m" > "check$m.txt"
    diff <(grep -E '^(CHARGE|SUMMARY)' "charge$m.txt") "check$m.txt"
done
cmp reps8.txt "$CODE/p16_m8_charge_reps.txt"
# Complete expected outputs. The GRAPH / CYCLE_LEN / PRIMITIVE_CYCLE_LEN lines are the published census of
# agent11_p16_m8_alltime_reproduce.sh. Positive control: the m=4 k=3 line (24+24 phase starts with Q=3/Q=6,
# times 4 columns) is the 96+96 cut-state split of Agent11E2P48M4Charge.
diff charge4.txt - <<'EXPECT4'
GRAPH M=4 nodes=14440 live=13868 dead=572 lost_symmetry=0 duplicate_axes=358 cycles=70 cycle_members=106 primitive_cycles=64 primitive_cycle_members=96
CYCLE_LEN 1 count=52
CYCLE_LEN 3 count=18
PRIMITIVE_CYCLE_LEN 1 count=48
PRIMITIVE_CYCLE_LEN 3 count=16
CHARGE M=4 k=1 P=16 cycles=48 starts=48 edge_checks=3072 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=undefined q3=[48,0,0] cycles_q9_zero=0 cycles_q9_nonzero=0
CHARGE M=4 k=3 P=48 cycles=16 starts=48 edge_checks=3072 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=[0,0,0,24,0,0,24,0,0] q3=[48,0,0] cycles_q9_zero=0 cycles_q9_nonzero=16
SUMMARY M=4 primitive_cycles=64 mod9_nonzero=16 mod9_zero=0 mod9_undefined=48 mod3_nonzero_starts=0 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0
EXPECT4
diff charge8.txt - <<'EXPECT8'
GRAPH M=8 nodes=10425680 live=10364408 dead=61272 lost_symmetry=0 duplicate_axes=14226 cycles=622 cycle_members=4250 primitive_cycles=552 primitive_cycle_members=4144
CYCLE_LEN 1 count=52
CYCLE_LEN 2 count=128
CYCLE_LEN 3 count=18
CYCLE_LEN 6 count=232
CYCLE_LEN 9 count=128
CYCLE_LEN 10 count=16
CYCLE_LEN 18 count=32
CYCLE_LEN 38 count=16
PRIMITIVE_CYCLE_LEN 2 count=128
PRIMITIVE_CYCLE_LEN 6 count=232
PRIMITIVE_CYCLE_LEN 9 count=128
PRIMITIVE_CYCLE_LEN 10 count=16
PRIMITIVE_CYCLE_LEN 18 count=32
PRIMITIVE_CYCLE_LEN 38 count=16
CHARGE M=8 k=2 P=32 cycles=128 starts=256 edge_checks=32768 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=undefined q3=[256,0,0] cycles_q9_zero=0 cycles_q9_nonzero=0
CHARGE M=8 k=6 P=96 cycles=232 starts=1392 edge_checks=178176 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=[336,0,0,528,0,0,528,0,0] q3=[1392,0,0] cycles_q9_zero=56 cycles_q9_nonzero=176
CHARGE M=8 k=9 P=144 cycles=128 starts=1152 edge_checks=147456 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=[1152,0,0,0,0,0,0,0,0] q3=[1152,0,0] cycles_q9_zero=128 cycles_q9_nonzero=0
CHARGE M=8 k=10 P=160 cycles=16 starts=160 edge_checks=20480 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=undefined q3=[160,0,0] cycles_q9_zero=0 cycles_q9_nonzero=0
CHARGE M=8 k=18 P=288 cycles=32 starts=576 edge_checks=73728 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=[576,0,0,0,0,0,0,0,0] q3=[576,0,0] cycles_q9_zero=32 cycles_q9_nonzero=0
CHARGE M=8 k=38 P=608 cycles=16 starts=608 edge_checks=77824 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0 q9=undefined q3=[608,0,0] cycles_q9_zero=0 cycles_q9_nonzero=0
SUMMARY M=8 primitive_cycles=552 mod9_nonzero=176 mod9_zero=216 mod9_undefined=160 mod3_nonzero_starts=0 edge_bad=0 col_mismatch=0 row_bad=0 start_disagree=0
EXPECT8
echo 'COMPUTED COMPLETE: decimal g=(01)^8, m8 primitive self-mirror cycles: mod-9 charge nonzero on 176 of 552 (all k=6), zero on 216, undefined on 160 (k=2,10,38); independent Python check agrees'
