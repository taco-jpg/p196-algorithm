# One-five-two: exact six/seven/eight older-column refinement

Status: SOURCE_ONLY_UNCOMPILED. No actual196 occurrence or global P196 closure is asserted. The two explicit interfaces have24 和32 arguments.

The existing `OneFiveTwoNextPorts.low_one_three_high_small_profiles` is consumed directly. Its four families, together with F in{6,7,8}, leave K=8. The new point endpoint `six_seven_eight_profiles` records the exact correlations:

| F | J | C | B | next low B | next reflected K/J/C/B |
|---|---|---|---|---|---|
|6|18|16|13|1|1/0/1/0|
|7|18|16|13|1|1/0/1/1|
|8|17|14|9|0|0/0/1/0|
|8|18|17|14|1|1/1/0/0|

All four rows share K=8 和 next low K/J/C=0/1/1. No still-later reflected carry is fixed.

The second endpoint `six_seven_eight_older_profiles` keeps the SAME M→K witness. Its previous M value9, previous low0 和 previous reflected1 force current M=18, current low0, next low1 和 current reflected1. The existing growth identity from Support203/205 then gives next K≥8 without restricting next M's reflected bit.

The third table row would give next K/J reflected carries0/0 while next K's low carry is0. Their column bounds imply next K≤9 和 next J≤9. The K nongrowing equation then has zero outgoing low carry 和 gives next J≥2·next K≥16, a contradiction. The remaining three rows all have next K reflected1, which the second endpoint also exports.

The generic32-argument endpoint explicitly requires i+1<N. For the actual i=16,F15=10 arm, the existing16<N plus N=17 would identify F15 with F2=13 by symmetry; thus that additional room can be derived within the actual caller. That actual24 attachment belongs to386 和 is not asserted by this generic source.

Reused private primitives are literal copies of the existing source bodies; no old profile or source-review suite is re-executed. New scalar validation contains13 universal implications,505 counterexample clauses 和517 checks. A parser-only False→0=1 representation correction is retained with its initial input/failure; no Lean source changed. Two builds 和 two author64 reports match exactly. Independent source review 和 strict Lean compile/replay/imported audit remain required.
