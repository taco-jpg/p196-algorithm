# Reached and transported signed quotient gauge

This addendum uses the unchanged decimal reverse-and-add step and the independently verified DynamicSignedQuotientLedger.

If step(N)=11P for a positive true predecessor N, let L=digits(N), d=digits(11P)-1, and g in {0,1} be the actual growth carry (d+1=L+g). With p padded to d, D the reverse-oriented binary predecessor carry mask, and C* the reversed multiplication-by-11 carry mask, the exact numeric identity is

    10^g P - rev_d(P) = 9 (D-C*).

On the physical phase-dependent axis m=d+g, differences δ_i=p_(i-g)-p_(d-1-i) use zero outside the padded support, and e_i=D_i-C*_i. A unique signed normalization gauge a on cuts satisfies a_0=a_m=0, a_i in {-1,0,1}, and

    δ_i=9e_i+10 a_(i+1)-a_i.
    a_i=a_(m-i),
    e_i+e_(m-1-i)=-(a_i+a_(i+1)).
    δ_i=a_(i+1)-a_i, unless both adjacent gauges are zero;
    then δ_i=9e_i.

In particular |δ|=3,4,5,6,7 are impossible in *every* reached divisible-11 quotient, using its genuine prior-growth reflection axis. This is not a fixed-calendar or fixed-cap assumption.

The second module transports the gauge through an actual step from any positive 11P. Write C,C' for old/new multiplication-by-11 carry masks, B for old quotient signed normalization tape (outgoing carries), and K for original reverse-add carry tape. In polynomial coefficient notation the identity is

    K=C'-C+C*+(1+z)B.

The new gauge is exactly the negative paired sum of old signed carries:
a'_i=−b_(i-g)−b_(d+g-i), with zero outside the valid old cuts, g the actual current growth. Consequently |b_j+b_(d-j)|≤1: two mirrored old signed carries cannot have the same nonzero sign. Both physical width cases are proven from actual original decimal digits and carry columns.

Independently strict Lean 4.19 and official lean4checker verified all six reached endpoints and both transport endpoints (only propext, Classical.choice, Quot.sound).
Sources: ReachedSignedGauge.lean imports DynamicSignedQuotientLedger; TransportedSignedGauge.lean imports ReachedSignedGauge. Both original source blobs are exact. The existing SignedImbalanceSafety addendum is separate.

No nonvanishing forward gauge/slip invariant, growing recurrence, or Lychrel seed follows yet.
