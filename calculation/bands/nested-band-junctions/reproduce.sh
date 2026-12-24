#!/usr/bin/env bash
# Reproduces the core computed theorems, genuine big-integer selftests, positive controls,
# and independent Python cross-checks for Task F1-C (NestedBand).
# Run from the repository root:
#   bash calculation/bands/nested-band-junctions/reproduce.sh         # core check (~2m)
#   bash calculation/bands/nested-band-junctions/reproduce.sh --full  # includes full 186-band census sweeps (~6m)
set -euo pipefail

DIR="calculation/bands/nested-band-junctions"
TDIR="calculation/obstructions/periodic-tails-no-centre"
BIN="$(mktemp -d /tmp/nested_band_bin.XXXXXX)"
trap 'rm -rf "$BIN"' EXIT

echo "=== 1. Compiling C++ tools into $BIN ==="
g++ -O3 -std=c++17 -pthread "$DIR/mc_shift_wire.cpp" -o "$BIN/mc_shift_wire"
g++ -O3 -std=c++17 -pthread "$DIR/top_band_mc2.cpp"  -o "$BIN/top_band_mc2"
g++ -O3 -std=c++17 -pthread "$DIR/sched_mc.cpp"      -o "$BIN/sched_mc"
g++ -O3 -std=c++17 -pthread "$DIR/seam_scan.cpp"     -o "$BIN/seam_scan"

echo "=== 2. seam_scan selftest (base-9 controls + 800 random multi-band checks) ==="
"$BIN/seam_scan" selftest

echo "=== 3. THEOREM WIRE-P11 & WIRE-P12 (C++ mc_shift_wire) ==="
"$BIN/mc_shift_wire" "$TDIR/lat/p00001110001_d11_scc0_len1_0.txt" stat         1 10 1
"$BIN/mc_shift_wire" "$TDIR/lat/p00001110001_d11_scc0_len1_0.txt" shift        5 10 1
for scc in scc1 scc2 scc3; do
  "$BIN/mc_shift_wire" "$TDIR/lat/1000_d12_${scc}_len1_0.txt" stat         1 10 1
  "$BIN/mc_shift_wire" "$TDIR/lat/1000_d12_${scc}_len1_0.txt" strict_shift 8 10 1
  "$BIN/mc_shift_wire" "$TDIR/lat/1000_d12_${scc}_len1_0.txt" shift        8 10 1
done
echo "--- p12m9 moving (Bud=8; reproduces P12M9SlowFrameDepth6 with shift-SCC filter) ---"
"$BIN/mc_shift_wire" "$TDIR/lat/1000_d12_scc0_len9_0.txt" shift 8 10 1

echo "=== 4. Positive controls: all 8 Lean neutral-wire bases stay ALIVE ==="
for spec in \
  "b2_1010_d4_scc0_len1_0.txt:4" \
  "b4_p100100_d6_scc1_len1_0.txt:6" \
  "b8_p10001000_d8_scc2_len1_0.txt:8" \
  "b11_p001001_d6_scc0_len1_0.txt:6" \
  "b16_p1000010000_d10_scc1_len1_0.txt:10" \
  "b17_p100001_d6_scc1_len1_0.txt:6" \
  "b26_0101_d4_scc2_len1_0.txt:4" \
  "b32_p100000100000_d12_scc1_len1_0.txt:12"; do
  fn="${spec%%:*}"; bud="${spec##*:}"
  "$BIN/mc_shift_wire" "$TDIR/lat_ctrl/$fn" shift "$bud" 4 1 500000 | tail -n 2
done

echo "=== 5. Independent Python verifier + big-int selftest (wires & top-band) ==="
python3 "$DIR/indep_wire_mc.py"
python3 "$DIR/indep_top_py.py" selftest
python3 "$DIR/indep_top_py.py" 10 1000 6 stat 0 6 0
python3 "$DIR/indep_top_py.py" 10 1000 6 strict_shift 8 6 0
python3 "$DIR/indep_top_py.py" 10 1000 15,15,0 strict_shift 8 6 0
python3 "$DIR/indep_top_py.py" 10 10 6,0,0 stat 0 7 0
python3 "$DIR/indep_top_py.py" 10 10 18,9,0 strict_shift 4 7 0

echo "=== 6. sched_mc top exact fixed-(N=60, delta=10) closure ==="
"$BIN/sched_mc" top 10 10 15,7,9,11,3 60 10 16 1 4000000 0 | grep -E "^(#|  =>|SUMMARY)"
"$BIN/sched_mc" top 10 10 6,6,0,6,0   60 10 16 1 4000000 0 | grep -E "^(#|  =>|SUMMARY)"

echo "=== 7. THEOREM OC-B: p12m9 stationary birth-tower closure (L=24, 36, 48) ==="
cp calculation/periodic/interface-towers/closed-history-chains/src/ifc.cpp "$BIN/ifd_sub.cpp"
patch -s "$BIN/ifd_sub.cpp" "$DIR/ifd_sub.patch"
g++ -O3 -std=c++17 "$BIN/ifd_sub.cpp" -o "$BIN/ifd_sub"
for L in 24 36 48; do
  "$BIN/ifd_sub" 10 0001 "$L" -iffile "$DIR/p12m9_hard.txt" | grep -E "^(BIRTHS|IFB_WORD)"
done

if [[ "${1:-}" == "--full" ]]; then
  echo "=== 8. Full sweeps: p12m9 L=60, [6,6,0,6,0] all-phase, and 186-band top_band_mc2 ==="
  "$BIN/ifd_sub" 10 0001 60 -iffile "$DIR/p12m9_hard.txt" | grep -E "^(BIRTHS|IFB_WORD)"
  for tau in 0 2 4 6 8 10; do
    "$BIN/sched_mc" top 10 10 6,6,0,6,0 60 10 16 1 4000000 "$tau" | grep "^SUMMARY"
  done
  "$BIN/top_band_mc2" batch 10 1000 "$DIR/bands_1000.txt" stat         0 18 1 3000000
  "$BIN/top_band_mc2" batch 10 1000 "$DIR/bands_1000.txt" strict_shift 8 14 1 3000000
  "$BIN/top_band_mc2" batch 10 10   "$DIR/bands_10.txt"   stat         0 18 1 3000000
  "$BIN/top_band_mc2" batch 10 10   "$DIR/bands_10.txt"   strict_shift 4 14 1 3000000
fi

echo "=== ALL REPRODUCE CHECKS PASSED ==="
