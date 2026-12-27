# Opposite A9 cuts through an existing all-nine pair

This endpoint is conditional on the complete existing `MirroredPairRecord` at the same `v` and `selected`, together with `v+2<A`. It does not construct another pair or choose a new selected exit. The original pair, its strict position below the selected exit, its complete U/T/R/Q results, and its incoming E/U/T/R frame are returned unchanged.

The incoming older-A frame is exactly E(v)=8, A(v)=9, reflected A carry at A-v equal to 0, reflected carry at A-(v+1) equal to 0, and forward A carry at v+1 equal to 1. This differs from a regular matched base: its forward and reflected cuts are opposite. In particular, the existing matched-base0 and matched-base9 contracts cannot be applied by looking only at the coefficient 9.

Put p=v+1 and q=p+1. The given pair supplies E(p) in {1,10}, E(q) in {8,17}, and all actual E carry correlations. The growing A column at p becomes E(p)=output A(p)+9. Therefore E(p)=10 and output A(p)=1. The actual reflected A carry at p is zero, which bounds A(p) by 9. Its actual low carry is one; the exact quotient/remainder identity then forces A(p)=0. The next A low carry is zero. The first E reflected/forward cuts are both one.

At q the growing A equation is E(q)=output A(q)+A-back(q), so E(q)<=10. Of the pair's two alternatives only E(q)=8 remains. The exact column balance is A(q)+A-back(q)=8+10*A-low(q+1). The literal accepted bounded-base helper, with base 8 and actual reflected/forward recurrences, gives A(q)=8+9*A-back(q) and A-low(q+1)=A-back(q). Both terminal A8 and A17 remain; no inner carry is selected freely.

The accepted pair-to-frame helper yields the same mirrored 010/101 E/U/T/R frame at v+2. Both original A column balances are also returned. This is a transition to a regular base8 frame under the existing complete pair, not an assertion that the next U is nine or that the frame persists indefinitely.

For the intended indexed caller, the already frozen stronger stop room says pStop+2<E, where pStop=k+2*pairCount+1 and E=A+1. Hence v+2<A for every previous pair v=k+2*r with r<pairCount. The input pair is already one of the ordered records of that same paired stop. The endpoint itself keeps its room premise explicit; no actual13 wrapper or finite induction is added here.

The earlier supplier lookup is retained separately. Exact EightOne32 plus NineFollowing33 covers the preceding matched base1 branch; accepted E17 R3 plus the source-only mirrored OneEleven32 covers the opposite E17/A9 branch. Their current source/native statuses remain distinct. No scalar census, native execution, provider-original acquisition, or reference/main mutation was performed for this source.
