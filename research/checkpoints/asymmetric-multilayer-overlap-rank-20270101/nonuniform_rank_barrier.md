# Nonuniform signed-loop rank barrier (2027-01-02)

Status: universal paper identity by independent agent #1122, exact executed Python diagnostics, and independently checked Lean algebra. Not an all-time result. The physical block/carry and conditional rank arguments remain paper proofs, not Lean theorems.

The previous six-clock collapse used one periodically repeated C B^b A^a block. Here allow ANY finite nonempty word P in the three exact signed-coalescence loops C,A,B of cross_width_rank.md, in arbitrary order, including different lengths, independently chosen runs and no periodicity. Require at least one C for safety at every clock. The signed carry state at each loop boundary is the same; each loop has a valid zero short center, so the existing signed telescoping equality applies without alteration. With h equal to the length of the concatenated long half-folded word, W=2h, the two true widths are W and W-1, both sources nonpalindromic from odd exterior folded sums 1 and 11. Let M0 be the common target, M_(t+1)=M_t+reverse_decimal(M_t), E=10^W.

## Exact nonuniform carry law

The following table lists units-first block strings for the low and reflected high halves, respectively. The low half traverses P, the high half traverses reverse(P).

| loop | t | U | V |
|---|---:|---|---|
| C | 0 |1219801|0980221|
| C | 1 |2439602|1960442|
| C | 2 |4879204|3920884|
| C | 3 |8660597|7949579|
| C | 4 |8420095|5900248|
| A | 0,1,2,3,4 |11,22,44,88,77|same|
| B | 0,1,2,3,4 |121,242,484,869,838|same|

At t=0 the folded loops normalize with zero boundary carry in both directions (each begins/ends below 9 or resets at its endpoint); the three flat transitions t=0..2 have local integer sums U+R(V), V+R(U) that exactly equal the listed next block with no overflow. For t=3 every aligned raw digit sum is at least 9: C=(17,13,11,9,9,18,14), A=(16,16), B=(17,12,17), or their reverses. The outer sum is 16 or 17 so every carry is one. Let X be the concatenated t=4 row using incoming carry one even at the units. This row is an actual palindrome of width W: V4=R(U4). Its first/last digit is 7 or 8. The real initial carry is zero and final carry one, giving M4=X+E-1. Its actual reversal is 10X-E+1, since only the units digit was reduced by one and the extra leading 1 reflects to units. Thus M5=11X.

For multiplication by 11, the raw coefficient at i is x_i+x_(i-1), with x_-1=x_W=0. It is symmetric over W+1 digits. In each t=4 tile define a local carry tape by forcing the carry OUT of its first digit to be one, then using ordinary binary carries through the remaining digits. This is exact at every interior tile boundary since all endpoints of t=4 tiles are >=5, hence the boundary adjacent sum is >=10. It applies across the true center as well. The low C,A,B carry strings are 1100001,11,111; the high C,A,B strings are 1110001,11,111. At the actual units, x0=7 or 8 implies outgoing carry zero, not one. At the next digit the raw sum is >=10 so actual carry rejoins the local tape immediately. The final raw x_(W-1) plus incoming carry is 8 or 9, hence no further overflow. Let D be the numerical value of the REVERSED concatenation of these local carry strings across both halves. Then the reflected real carry tape is D-E/10. Reversing the raw symmetric product and its carry corrections gives exactly

    M6=22 X-99(D-E/10).

This is a signed packet correction with all center and terminal carries included; no assumption of uniform stock.

## Exact telescoping rank obstruction

For each of the SIX oriented tile types, let u0,u1,x be its three local integer values from the table and d its contribution to D (reverse of the local carry string in the opposite reflected tile). Let l be its length. Direct integer substitution verifies

    990000 d = 28746149 u0 - 17758239 u1 + 1109890 x - 989(10^l-1).

Multiplying by the positional weight of each oriented tile and summing telescopes the last term to -989(E-1); all other terms are ordinary digit concatenations. Substituting the exact M4 and M6 equations yields the universal identity

    10000 M6 = -28746149 M0 + 17758239 M1 - 889890 M4
               + 989879 E - 890879.

It holds for arbitrarily nonuniform P, with no periodic or residue-balance premise.

Suppose m>=3 and Q=10^m-1 divides M0,M1,M4,M5. Because M5=11X and M4=X+E-1, Q divides 11(E-1). Hence Q/gcd(Q,11) divides E-1. The multiplicative order of 10 modulo Q/gcd(Q,11) is exactly m: it divides m, but a proper divisor is <=m/2 whereas Q/gcd(Q,11)>10^(m/2) (for m=3 gcd=1, for even m>=4 the bound follows directly). Thus m divides W and E=1 modulo Q. Reducing the universal identity gives 10000 M6=99000 modulo Q. Cancel 1000, coprime to Q:

    10 M6 = 99 mod Q.

Consequently gcd(M6,Q)=gcd(99,Q), equal to 9 for odd m and 99 for even m. In particular no uninterrupted retained rank m>=3 can survive these six clocks, even with arbitrary nonuniform placements of the three coalescent loop species, regardless of how one coordinates their phase charges.

Safety: at t=0,1,2 an occurrence of C has unequal third reflected digits 1/2,3/4,7/8; at t=3 its first reflected digits 8/9 differ. At t=4 the actual outer digits are 6 or 7 and 1. At t=5 the actual outer digits are 7 or 8 and respectively 8 or 9. At t=6 the actual outer sum 15 or 17 yields leading 1 and units 5 or 7. Thus all seven are nonpalindromic when P contains C. Widths W,W,W,W,W+1,W+1,W+2, calendar FFFGFG, with all prefixes 2G-T<=0. The two coalescent predecessor paths add one earlier F or G and satisfy the bound.

This is a genuine arbitrary-length obstruction to compensating the sixth-clock defect by redistributing the previously known signed loops, not an obstruction to a different signed loop species, rank loss/regain, or all-time palindrome avoidance. Next distinct direction: seek new signed-coalescence loops outside C/A/B whose local reflected carry charge violates the displayed linear identity while preserving the actual carry calendar; alternatively allow explicit rank loss and genuine later recovery. No all-time closure.

Exact Python diagnostic: all 1092 nonempty tile words of length <=6, 100 random nonuniform words, 10 nonuniform phase-balanced rank controls; 1202 passed. The universal result is algebraic, not inferred from the finite tests. Original author's local runtime lacked Lean 4.19; Serotine returned AGENT_LIMIT.

## Independent arithmetic verification (2027-01-02)

[NonuniformRankBarrier.lean.txt](NonuniformRankBarrier.lean.txt), exact Git blob `f932b9d31d33625601b248ed552d3105d9424321`, repairs the original source-only draft without changing its three statements. Two independent strict Lean 4.19.0 (`-t 0`, warnings as errors) checks and the root's official `lean4checker` replay passed. `oriented_tiles` depends on no axioms; `append_charge` and `six_clock_identity` depend only on `propext` and `Quot.sound`. The original filename is retained to avoid duplicate source and preserve checkpoint links. The verified statements are respectively the four distinct numeric oriented-tile charge identities, algebraic concatenation of charge, and the displayed six-clock identity conditional on the aggregate charge and the M4/M6/E equations. The actual decimal realization, true-width carry argument and modular rank implication are independently reviewed paper mathematics; they are not included in these three Lean endpoints. No different-rank renewal or Lychrel existence is established.
