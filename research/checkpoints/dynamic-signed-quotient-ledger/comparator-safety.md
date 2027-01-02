# Exact global comparator and palindrome exclusion

This addendum imports the independently verified TransportedSignedGauge and SignedImbalanceSafety modules and keeps the original decimal reverse-and-add semantics.

For a reached positive divisible-11 state n=11P, with previous growth g, physical padded quotient axis d, symmetric gauge a, old reflected ordinary carry mask D, and signed current quotient normalization b, the affine raw map is p_i+p_(i-g)−9D_i, with zero outside support. Its signed carry is exactly t_i=b_i+a_i. If r_i is ordinary carry for the reference raw map p_i+p_(i-g), the comparator U_i=r_i−t_i is binary and

    U_(i+1)=1 iff reference_digit_i < 9 D_i + U_i.

In the prior-growth case g=1, r is exactly the multiplication-by-11 carry and the new slip coefficient on paired old cut j,d+1−j is exactly

    U_j−U_(d+1−j).

The general next-slip transport identity uses (c_j−b_j)−(c_(d+1−j)−b_(d+1−j)), where c is multiplication-by-11 carry. Any nonzero such slip in the reached next quotient certifies an actual nonpalindrome.

A reached palindrome necessarily has |shifted quotient skew|≤1. If its prior step is flat, all prior reflected ordinary carries are zero and its gauge is nonnegative; if its prior step grows, its quotient multiplication carry is zero and its gauge is nonpositive. In particular an old paired signed normalization carrying both positive and negative pair sums proves the actual next state nonpalindromic independently of growth.

Strict Lean 4.19 and independent official lean4checker passed all eleven printed endpoints with only standard axioms (propext, Classical.choice, Quot.sound). Exact source b1cccb0e16995b7f1efb3724caaab2baf3e4da53.

These are unconditional arithmetic and one-state/one-step safety certificates. Neither nonvanishing of the comparator mismatch nor persistence of mixed paired signed carries has been proved. For example even a reached odd quotient digit-sum slip may be followed by a palindrome: P=96449 gives quotient 950140 then 1360631, whose 11-fold value is 14966941. No Lychrel claim is made.
