# Scalar descending-seam rank gain: exact nine-clock cycle and minimal physical-head obstruction

This is a conditional scalar result for the descending-seam mask adapter, not a decimal Lychrel seed. It does not claim all-time safety, a realized mask, or a true middle digit.

Let `R_k` reverse exactly k decimal digits (including leading zeros), and
`Φ_k(W)=|W+R_k(W−1)−10^k|`. In the proposed scalar mask adapter
W=11|D|>0 and k=s+2, with k'=k+g for the actual decimal growth bit g.
Consider the nondepleting-rank architecture W=10^b A, 10∤A, 11|A,
Δ=k−2b≥digits(A−1). Writing W−1 as
`0^b | (A−1)_Δ | 9^b` gives exactly
`Φ_k(W)=10^b Φ_Δ(A)`.
If B=Φ_Δ(A)>0 and e=v_10(B), the next normalized state is
A'=B/10^e, b'=b+e, Δ'=Δ+g−2e. The same finite cap bound is not assumed
to apply to other architectures. For bounded Δ and p>Δ, the scalar profile
of W−1 is nondecreasing in each MSD-index residue lane modulo p, since
any two symbols p apart cannot both lie in the short middle cap.

## Positive scalar result (not an actual decimal orbit)

At arbitrary b≥0:
| A | Δ | g | e | next A |
|--:|--:|--:|--:|--:|
| 5885 |4|1|1|77|
|77|3|0|0|253|
|253|3|0|0|495|
|495|3|0|0|11|
|11|3|1|0|979|
|979|4|0|0|231|
|231|4|0|0|9449|
|9449|4|0|0|7898|
|7898|4|0|0|5885|

All coefficients are positive multiples of 11 and satisfy their padded
bounds. Thus the scalar repeats in nine clocks with b+1, k+2, and p=5
monotone profiles. The checked Lean source proves each padded reflection
using original `DecimalDigits.value/reflected`; the independent literal
checker verifies 369 scaled steps. But the calendar GFFFGFFFF has growth
density 2/9, less than the already-proved original `width_lower_bound`
of 1/4 asymptotically. It cannot be an infinite physical decimal calendar.

## Complete minimal Δ≤4 physical-head exclusion

In this architecture a gain implies the padded sum X+R_Δ X−(10^Δ−1)
has zero outer signed coefficient, where X=A−1. If Δ≤3, a nonzero gain
is impossible: for Δ=2 the sole complementary-endpoint multiple 55
maps to zero; for Δ=3, leading+units=10 contradicts three-digit
divisibility by 11 (the middle digit would be 10 or −1). Leading
padding cannot give a gain because the unit of A is nonzero.

At Δ=4 a gain has e=1: if two extreme signed coefficient pairs were
zero, the whole sum would vanish. A gain state on an infinite bounded
Δ≤4 path, after at least one previous step, must have been produced by
a Δ=4 unscaled nongrowth step; a smaller Δ or a preceding gain could
not yield an unscaled four-digit coefficient. Its leading and units
digits are either equal or adjacent, since it is the magnitude of a
symmetric signed decimal polynomial with coefficients in [−9,9], and
no leading-width drop. Complementary endpoints therefore require 5,5.
The remaining signed coefficient pair gives precisely
A=5005+110j=5jj5, 0≤j≤9. Its scalar image is 110|2j−9|.
Thus all postgain roots are
A∈{11,33,55,77,99}, Δ∈{2,3}. The head coordinate h is the actual first
folded digit sum, 1≤h≤18.

The original first-column carries give:
- F: h≤9, next h=2h or 2h+1 (the latter only h≤8).
- G: h≥9, next h=10 if h=9, otherwise h−9.

The finite graph uses exactly these necessary head transitions and the
scalar update above, restricted to Δ=2,3,4. It is an overapproximation
of whole-row realizations, not a converse. From the 180 postgain roots
there are 904 reachable states and 1025 edges, 276 sinks; its longest
path is 12 clocks. All 3 gain edges are (5885,4,h)→(77,3,h−9) for
h=16,17,18. The finite kernel checker uses direct frontier expansion
with multiplicity, yielding [180,243,386,533,684,821,881,811,665,423,
224,82,21,0] at depths 0 through 13. Hence there is no infinite
trajectory in this minimal nondepleting-rank architecture: without
infinitely many gains the bounded Δ forces bounded physical growth,
contrary to the original unbounded-width theorem; after any gain
beyond the initial root, one of the complete postgain roots is reached
and 13 further transitions are impossible.

The graph's postgain-root reduction and whole-mask adapter remain
analytic premises, not claims proved by the Lean graph theorem.
The latter certifies the exact padded scalar cycle, its scaling, and
the empty 13th frontier of the stated necessary head graph.

Verification: strict Lean 4.19.0 warningAsError and independent
lean4checker both passed source `321998007760346b0dcefd0afa756fe6dbd77ab4`.
Six endpoints have only standard axioms; `nine_coefficients` and
`frontier13_empty` are axiom-free. Independent literal checker
`4287fced72ffdd2bd90a89be80c18a9f4c4324cf` passed exactly the counts above.
No larger Δ scan, no physical Lychrel witness.
