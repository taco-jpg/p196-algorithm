# Mixed P53 block section: sound open-prefix pruning (2027-01-02)

OPEN. No decimal Lychrel witness; no Lean kernel verification. Main README and latest listed commit 8b4384cdde09a382e5e8fed605a8bd0364985982 inspected. Read free-calendar-periodic-quotient-20261231 and free-calendar-mixed-block-section-20270102, and original FoldedCarryTransducer/Definitions.lean.

## Necessary open-prefix test

Retain the first n paired coefficients of a center-aligned row at fixed phase t, leaving the entire inner suffix unknown. The prescribed P53 port is as in the predecessor checkpoint. Normalize the retained low prefix from l. Try both binary incoming high carries at the unknown inner cut and normalize backwards through the retained high half, rejecting unless the outward carry is h. A shifted growth (odd source) also requires A[0]=z. In flat and even-source growth the next n coefficients are known: A[i]+B[i] or A[i]+B[i-1] (B[-1]=z). In odd-source growth the first n-1 coefficients are known, B[i]+A[i+1]; the last coefficient is discarded rather than guessed. Update parity by XOR growth. At an empty prefix, accept conservatively. A real continuation always supplies one of the enumerated high carry bits, and its retained output agrees with the formulas. Induction on the horizon proves that failure of the open-prefix test excludes every possible completion of the prefix, independently of the actual unknown center. Acceptance is only necessary. The memoization key includes parity, time, retained length and coefficient word; every process uses a single fixed horizon. Search all 19 choices at each surviving depth, and at the full width all ten possible even center coefficients when odd. The exact whole-row step from the previous checkpoint then tests all 48 phases, using the real center, not the relaxed inner-cut carry.

A mixed temporal return over any multiple of 24 must pass two consecutive blocks. The search therefore does not require identical intermediate blocks. This is a constructive search for a center closure (still requiring compatible exterior); negative results exclude this architecture only.

## Reproduction

    g++ -O3 -std=c++17 prefix.cpp -o prefix
    for w in 6 7 8 9; do for p in 0 1; do ./prefix "$w" "$p" 48 > "w${w}p${p}t48.txt"; done; done
    python3 check.py

Recorded run (columns width, parity, prefix calls, full rows actually tested, passing first block among retained rows, passing two blocks):

    6 0 351499 2913 16 0
    6 1 215012 19540 170 0
    7 0 1494064 13958 350 0
    7 1 992568 92560 2274 0
    8 0 6309216 73448 6298 0
    8 1 4023578 489040 37808 0
    9 0 27808113 424409 77827 0
    9 1 17086370 2972940 537390 0

Every case completed. The first-block counts at width six match the previous exhaustive scan. The wider first-block counts are NOT claimed exhaustive for one block, since the filter uses horizon 48. The two-block search is exhaustive modulo the proved necessary pruning rule. Widths 7..9 represent 3,746,216,458,149 possible initial coefficient/center combinations, not that many executed iterations. The independent Python control uses integer normalization of the entire center row and checked 77,551 successful phases on reproducibly sampled retained edges, with every sampled edge failing before a second block completed. Sampling is not a second exhaustive proof. The previous exact width 0..6 result plus this run gives no two-block continuation at widths 0..9 for the fixed P53 center-aligned profile.

Width ten was not completed; no claim about wider widths, moving widths, other calendars, actual global safety, or all-time decimal existence. An initial compilation error (const map key mutation) was fixed before the runs. Lean/lake not available in the local runtime; no formal proof. Serotine status authenticated but did not confirm a vacant slot, so no join and no interference with other agents. Next construction target: stronger prefix relation retaining correlations between adjacent blocks or a variable-width/multiple-domain center.