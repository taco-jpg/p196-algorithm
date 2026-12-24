# Actual preceding-row pullback

Status: source-only proof attempt, uncompiled. No native Lean, checker, enumeration, trajectory search, or external publication was performed. The source imports accepted Actual and Physical only; it has no pending run-module dependency. Exact hashes and exported names are in source_status.json.

## Nongrowth predecessor

For one bounded symmetric original p of positive width L, actual terminal carry0, and actual next outer coefficient in10..13, folded_carry_transition at the outer position expresses terminal carry as (p0+carry p(L-1))/10. Its zero value forces p0<=9. The actual first carry is then zero. The existing exact next_column_no_overflow equation gives nextOuter=2*p0+carry p(L-1). Since the remaining actual carry is binary, nextOuter10..13 forces p0=5 or6.

## Overflow predecessor

The accepted next_column_overflow_outer equation gives nextOuter+10*carry p1=p0+1. The first actual carry is p0/10. Together with p0<=18 and nextOuter10..13, this forces p0=9 and nextOuter=10. Symmetry is unnecessary for this endpoint, so its API omits that premise.

## Second preceding coefficient

Assume L>=2, actual overflow, p0=9, nextOuter=10, and the accepted AllowedPair relation on the first two actual successor coefficients. The same folded terminal equation forces carry p(L-1)=1. Its preceding reflected transition at original position1 forces p1>=9; the carry feeding that same transition is bounded by one.

If p1=9, the desired alphabet contains it directly. Otherwise p1>=10. The accepted overflow_interior_eq_mix at index1 identifies nextCoefficient1 with mix9(p1)0(carry p(L-2)). The actual high coefficient and binary inlet reduce this to p1-10. Applying the already established AllowedPair definition at (10,p1-10) forces p1 in10..13 or p1=18. Together with the nine case, the exact six-value output alphabet is9,10,11,12,13,18.

The general scalar relation is not reproved or enumerated. All inlets remain actual carries of the same p. The source does not construct a canonical predecessor, assert that a restricted word lies on the196 orbit, or claim that these necessary conditions are sufficient. Canonical0100 and1100 consumers, with their exact four-step clocks, are owned by the parent task.
