# Exact inverse P53 cap splicing (2027-01-01)

OPEN. No accepted decimal existence proof was found in main README or recent commits through 6e9d46683673cd1b2518aa0e781a34230a0a4aa4. Read the required free-calendar-periodic-quotient checkpoint and p53-direct-functional-return-20270101. Distinct approach: invert the exact physical partial map, using backward extensions to discover mixed temporal blocks instead of brute force cap roots. This is a constructive witness search, not a global exclusion or Lean proof.

At each paired column, given outer carries l,h and previous high emitted digit z, enumerate q in 0..18 and v in {0,1}. Write (u,A)=divmod(q+l,10), B=q+v-10h in 0..9. Flat step requires A+B=target[i]. Growth from even requires A+(i==0?9p:z)=target[i]. Growth from odd requires at i=0 q=9 and A=9(1-p), and thereafter A+z=target[i-1]. The new inward carries are u,v; on growth store z=B. At the true center:
- even source: require l=h; on growth require 2z=target[w].
- odd source: choose an even q in 0..18, normalize (h,C)=divmod(q+l,10); require 2C=target[w] for flat or C+z=target[w-1] for growth.
The first and last carry constraints are p and 1-p. These conditions are necessary and sufficient by concatenating actual low/high column equations; no assumed center reflection beyond the physical symmetric source. Memoized failed states (i,l,h,z) suffice to decide existence of an individual predecessor, with at most 44 states per layer. Randomized order only selects which predecessor to return; no individual inverse-call cutoff. The multistep search is heuristic, not exhaustive. A repeated complete cap at the same phase modulo 24 is a genuine closed path of the P53 physical quotient; each 24 clocks adds 3 pairs of raw9 reserve, independent of initial reserve k>=1. The prior P53 exact physical and all-phase nonpalindrome argument then gives an all-time seed from the first ordinary image. No such repeat found.

Reproduction:
    g++ -O3 -std=c++17 inverse.cpp -o inverse
    ./inverse test
    ./inverse 5000
    ./inverse 20000

Executed controls: exhaustive single-step target comparison against full forward enumeration for widths 1..3, all 12 clock phases and both parities: 955548 targets; 355455 successful independent whole-number decimal-digit additions with positive seed construction, actual true center, exact stock gain and nonpalindrome check. No assertion failed. The inverse calls in the search also independently replay each selected predecessor through the forward cap map.

Complete 5000 run: 68 width/root batches, widths 7..40, roots 0 and 4, 340000 trials, 837301 inverse calls, 497301 successful predecessors, max guarded lifetime 43; no cycle.
Interrupted 20000 run: 49 completed batches (root 0 widths 7..40; root 4 widths 7..21), 980000 trials, 2455853 inverse calls, 1475853 successful predecessors in completed batches; max guarded lifetime 65 (root 0 width 28). No cycle observed. Remaining batches not claimed.
Selected completed 20000 rows (root width max inverse success):
0 15 45 51948 31948
0 28 65 46576 26576
0 32 57 45061 25061
0 33 49 44663 24663
4 13 49 54051 34051

Source Git blob 7a5d93f5deba17a63a79690a7346be8a2f0c042a, SHA256 a294eb7e7e75df03ea62cc22faa439a15817246e0ac69c5b63c9b4bf92ef2cc9; exact readback matches local executed source. Lean unavailable locally, so no new kernel verification. Serotine authenticated but no available slot disclosed; no registration or interference. Next target: exact enumeration of alternative predecessor branches near the longest surviving mixed blocks, with simultaneous forward/backward viability and root-boundary alignment rather than selecting a single predecessor.
