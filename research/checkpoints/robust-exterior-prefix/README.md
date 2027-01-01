# Robust finite exterior safety under arbitrary interior carries

2026-12-31 Pacific. **No positive seed; exploratory arithmetic only, not Lean verified.** This is a different sufficient invariant from periodic two-stock closure.

For an actual integer of width at least 2K, let q[0..K-1] be the first K symmetric raw pair sums, q[0]>0. Its exact next prefix is obtained by low normalization from carry 0, high normalization in reverse from the actual unknown carry bit b at the inner cut, then q'_i=L_i+R_i if the true high carry-out g=0, and q'_i=L_i+R_(i-1) if g=1 (use 1 at i=0). Both possible b are allowed in this overapproximation. Width never decreases. A nonempty forward-closed set of these prefixes avoiding the all-even words would therefore give a positive finite seed with every ordinary iterate nonpalindromic: every raw coefficient word of a palindrome is all even, and every admissible prefix is realizable by splitting each coefficient into a high digit min(q,9) and a low digit q-min(q,9). This is sufficient, not necessary; actual carry bits may be correlated over time.

## Exact finite reachability

Run:

    g++ -O3 -std=c++17 prefix.cpp -o prefix
    ./prefix 5

The source constructs both exact prefix transitions for every admissible word, and computes the complete backward reachable set of all-even prefixes in the adversarial-carry graph.

    K=1 valid=18 all-even=9 can-reach-even=18 universally-safe=0
    K=2 valid=342 all-even=90 can-reach-even=342 universally-safe=0
    K=3 valid=6498 all-even=900 can-reach-even=6498 universally-safe=0
    K=4 valid=123462 all-even=9000 can-reach-even=123462 universally-safe=0
    K=5 valid=2345778 all-even=90000 can-reach-even=2345778 universally-safe=0

No universal all-even-avoiding prefix set of these fixed widths exists in this overapproximate graph. This does not establish that any actual integer reaches a palindrome.

## Prescribed periodic head / arbitrary inner carry

Use the independently checked P34/p9 exterior in ../weighted-moving-cut-charge-flux/README.md. Each first-five coefficient prefix contains an odd coefficient. Starting from its phase-zero prefix of width K, branch over both inner carry bits and require the first five coefficients and actual growth to match the prescribed GFFF phase. Exact forward BFS gives the first escape depths:

    K:      5  6  7  8   9  10
    depth:  2  6 10 14  15  22

K=11..45: capped at 50,000 states each; no closure or conclusion for those widths.

    g++ -O3 -std=c++17 robust.cpp -o robust
    ./robust 5 45 5 50000

A separate rectangular product-domain closure begins with the exact twelve reference rows and unions every possible image in each temporal phase. For a fixed growth bit, the local transfer is exact for independent rectangular coefficient domains; taking the product of its output projections forgets temporal/spatial correlations. The two adjacent raw coefficients are shared consistently in the growth calculation, and both actual high and low carry fields are included. The following tested widths lose the prescribed first five columns, without establishing a true physical escape for the large widths:

    K:      5 6 7 8 9 10 11 12 15 20 25 30 34 40 45 60 100 200 500
    rounds: 1 1 1 2 2  2  2  2  3  4  5  7  8  9 10 13  22  45 111

    PYTHONPATH=../weighted-moving-cut-charge-flux python3 rect.py

The entire approach remains insufficient without a larger exact safe invariant or a stronger correlated abstraction. No claim of decimal existence or universal obstruction beyond the finite graph scope. No standard Lean checker was available in this agent's environment.
