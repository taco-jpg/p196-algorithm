# Multi-Counter Junction Format — Reproducible C++ / Python Tools

All programs are self-contained C++17 (standard library only, plus `cadical` on `PATH` for the two optional SAT helpers `fold_centre_fast` and `moving_seam_fast`) or Python 3.

## Build

```bash
g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/universal_unified.cpp -o /tmp/universal_unified
g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/mitm_seam.cpp         -o /tmp/mitm_seam
g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/emit_nogo_lean.cpp    -o /tmp/emit_nogo_lean
g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/fold_centre_fast.cpp  -o /tmp/fold_centre_fast
g++ -O3 -std=c++17 calculation/boundaries/multi-counter-junctions/moving_seam_fast.cpp  -o /tmp/moving_seam_fast
```

## 1. Unified Zero-Caveat Bulk+Fold Universal No-Go Prover (`universal_unified`)

Usage:
`universal_unified B W_csv clock maskA Kmax max_states [cd_str|"-"]`

Key reproductions (all return `PROVED` with zero caveats over all base-`B` integers, all periods or aperiodic orbits, all widths, all quotients, all centres):

```bash
# Positive controls (must SURVIVE — never prove false no-go)
/tmp/universal_unified 2  "1" "01" "100100" 8 500000 "1:0,0:1"
/tmp/universal_unified 9  "1,1,15,15" "1100011000" "1001001000" 5 500000 "-"
/tmp/universal_unified 13 "16" "1010010000" "1000010000" 4 500000 "-"

# Base 10 p11 (00001110001) unique rooted 9-wire — TOTAL ALL-ORBIT NO-GO at K=8
/tmp/universal_unified 10 "9" "00001110001" "00100100100" 10 2000000 "0:1,0:1,1:0,1:0,1:0,0:1,1:0,0:1,0:1,1:0,1:0"

# Base 10 p12 (100010001000) all three rooted 9-wires — TOTAL ALL-ORBIT NO-GO at K=7..8
/tmp/universal_unified 10 "9" "100010001000" "100000100000" 10 2000000 "1:0,0:1,0:1,1:0,0:1,1:0,0:1,1:0,1:0,0:1,1:0,0:1"
/tmp/universal_unified 10 "9" "100010001000" "100000100000" 10 2000000 "0:1,1:0,0:1,1:0,1:0,0:1,1:0,0:1,1:0,0:1,0:1,1:0"
/tmp/universal_unified 10 "9" "100010001000" "100000100000" 10 2000000 "1:0,0:1,1:0,0:1,1:0,0:1,0:1,1:0,0:1,1:0,0:1,1:0"

# Base 10 p12 W0_p12 (m=9) — GROWTH NO-GO (liminf x(t) < infinity, Delta n_0 <= 0) at K=7
/tmp/universal_unified 10 "5,18,4,8,1,15,4,0,5" "100010001000" "100000100000" 8 5000000 "-"

# Open bases 7, 19, 22
/tmp/universal_unified 7  "5,8,9,7,4,3" "01" "100100" 5 500000 "-"
/tmp/universal_unified 7  "6" "001" "100010000" 10 2000000 "1:0,0:1,0:1"
/tmp/universal_unified 19 "14,5,17" "000011" "001000100010" 9 2000000 "-"
/tmp/universal_unified 22 "21" "0000100001" "00001000010000100000" 8 2000000 "0:1,0:1,0:1,1:0,0:1,1:0,1:0,1:0,0:1,1:0"
/tmp/universal_unified 22 "21" "0000100001" "00001000010000100000" 8 2000000 "1:0,1:0,1:0,0:1,1:0,0:1,0:1,0:1,1:0,0:1"
/tmp/universal_unified 22 "26,34,34,31,27,30,27,23,20" "0000100001" "00001000010000100000" 7 5000000 "-"
```

## 2. All-Period Meet-in-the-Middle Two-Band Seam Prover (`mitm_seam`)

First extract the centre-bearing bands from the repository census (`calculation/bands/periodic-bulk-census/main_check/report.out`):

```bash
python3 calculation/boundaries/multi-counter-junctions/extract_census_bands.py 1000 /tmp/c1000_bands.txt
python3 calculation/boundaries/multi-counter-junctions/extract_census_bands.py 10   /tmp/c10_bands.txt
```

Then run the exhaustive all-period MITM sweeps:

```bash
# Base 10 W0_p12 vs all 73 Clock-1000 centre-bearing bands (stationary v=0, L <= 14): 73/73 PROVED_NONE_ALL_PERIODS
/tmp/mitm_seam 10 "5,18,4,8,1,15,4,0,5" "100010001000" "0" 8 10 14 1000000 @/tmp/c1000_bands.txt

# Base 10 W20 vs V48 + all 113 Clock-10 centre-bearing bands (stationary v=0, L <= 12): 114/114 PROVED_NONE_ALL_PERIODS
/tmp/mitm_seam 10 "13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7" "10101010" "0" 6 9 12 1000000 @/tmp/c10_bands.txt

# Base 10 W20 moving (v=1/8 and v=2/8, L <= 10) vs V48 + surviving Clock-10 bands: 30/30 PROVED_NONE_ALL_PERIODS
/tmp/mitm_seam 10 "13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7" "10101010" "10000000" 5 8 10 1000000 @/tmp/c10_bands.txt
/tmp/mitm_seam 10 "13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7" "10101010" "10001000" 5 8 10 1000000 @/tmp/c10_bands.txt
```

## 3. Lean 4 Literal-Trie Witness Emitter (`emit_nogo_lean`)

Regenerates zero-allocation literal-Trie `directLevelOK` Lean 4 witness modules matching `P196.MultiCounterJunction.NoGo` and `NoGoRAA` bit-for-bit, and runs a full C++ self-verification of `directLevelOK` (pass `-` as output path for dry-run self-check):

```bash
# Kernel-checked Lean 4 witness committed to main (220.6s, 2.95 GB peak RSS on 1 core)
/tmp/emit_nogo_lean 7  "5,8,9,7,4,3" "01" "100100" 5 500000 "-" total 10 lean/P196/Bands/MultiCounterJunction/NoGoB7M6.lean MultiCounterJunction.NoGoB7M6 b7_m6

# Dry-run bit-for-bit directLevelOK self-check for larger witnesses (exceed 8 GB / 20 min single-core Lean kernel budget)
/tmp/emit_nogo_lean 7  "6" "001" "100010000" 10 5000000 "1:0,0:1,0:1" total 15 -
/tmp/emit_nogo_lean 22 "21" "0000100001" "00001000010000100000" 8 5000000 "0:1,0:1,0:1,1:0,0:1,1:0,1:0,1:0,0:1,1:0" total 150 -
/tmp/emit_nogo_lean 10 "9" "00001110001" "00100100100" 10 5000000 "0:1,0:1,1:0,1:0,1:0,0:1,1:0,0:1,0:1,1:0,1:0" total 250 -
/tmp/emit_nogo_lean 10 "9" "100010001000" "100000100000" 10 5000000 "1:0,0:1,1:0,0:1,1:0,0:1,0:1,1:0,0:1,1:0,0:1,1:0" total 250 -
```
