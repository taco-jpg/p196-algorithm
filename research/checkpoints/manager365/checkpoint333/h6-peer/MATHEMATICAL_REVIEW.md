# Independent H6/P14 same-next-exit review

## Verdict 和 exact scope

PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED for source f47860f156de9cabd9bfb0f416d3dbc92e7d520d, public6/97/3 audit6e613e2816450cffbe54e814af34a9b80f313d76 和 full330/2875/184 auditabb346204942580c89dba6f31f1a11f300731cd5. No candidate correction is requested.

Only the H6/P14 alternative of the supplied ReversedHDepartureAt is resolved. The whole supplied departure, existing ExitData, original count/walk/last step 和 H4 alternative remain. Root's later c3ed independent source-only peer7c6434eff2959f8825f53bfeeed736d3f7fd0a16 is joined additively; the author's historical ROOT_PENDING_AT_CONSTRUCTION field stays literal.

## Actual Q cell forces next H at most15

Write x=Q_(s+1), t=Q_s, l=ordinary Q cut(s+1), o=reflected Q cut(W-s), 和 a,b,c for Q ordinary(s+2), reflected(W-(s+1)), reflected(W-(s+2)).

The original H6 departure supplies exactly (t,l,o)=(5,0,0) or(14,1,1). The true growing cell supplies coefficient 和 carry bounds, a=(x+l)/10, b=(x+c)/10, 和
h+10(a+o)=x+t+l+b.
Both phases give t+l=5+10o, hence
h+10a=x+5+b.

If x>=10, the actual quotient forces a=1 和 x<=18 gives h<=14. If x<10, x<=9 和 b<=1 give h<=15. No next-H upper bound is assumed by the physical theorem.

The actual reflected indexing is exact: at i=s+1, the growing outer cut is W-(i-1)=W-s. Current 和 following reflected cuts are W-(s+1) 和 W-(s+2). No port from another position is substituted.

## Full next H/P cell classification

The original departure supplies H outgoing0/1 和 P outgoing1/1. These become the next cells' ordinary/reflected inlets. Let hl,hb,pl,pb denote their true outgoing bits. The complete cells give
hl=h/10, 1=(h+hb)/10, p+10(hl+1)=2h+hb,
pl=(p+1)/10, 1=(p+pb)/10, g+10(pl+1)=2p+1+pb.
The reflected equations imply h>=9 和 p>=9.

For h=9, these equations force hl=0,hb=1,p=9,pl=1,pb=1,g=0.
For h>=10, hl=1 和 p>=9 imply h>=14.
For h=14, hb=1,p=9,pl=1,pb=1,g=0.
For the remaining h=15, hl=pl=1, p=10+hb 和 g=1+2hb+pb. Both reflected bits remain their actual bounded carries, so g<=4.

Thus the source derives the low conclusion directly, without assuming that the next G lies in a separately chosen low/nine domain. As a consistency check, hypothetical next g=9 under the same cell inlets forces p=14,pb=0 和 then h=17,hb=0; that contradicts the genuine Q-derived h<=15. The retained full guard is not weakened or replaced.

## Correlated Q profiles

Combining the same quotient equations with the three H cases gives exactly the recorded necessary alternatives:

| Next H/P/G | Next Q 和 actual Q ports |
|---|---|
|9/9/0|Q4 with ordinary/current-reflected0/0, or Q13 with1/1|
|14/9/0|Q9 only with previousQ5/incoming0/0 和 outgoing/current/next-reflected0/0/0; or Q18 with ordinary/current-reflected1/1|
|15/(10+hb)/(1+2hb+pb)|Q9 only with previousQ5/incoming0/0 和 outgoing/current/next-reflected0/1/1|

For Q4/Q13/Q18, the remaining reflected bit is not arbitrarily fixed: the whole original growing cell, including its bit bound 和 reflected quotient, remains in H6FollowingPorts. The H/P cells 和 both previous phases also remain. These are necessary compatible profiles, not assertions of whole-word or actual196 realization.

## SAME original exit 和 physical room

Current G_s=9 comes from the supplied departure. Original G_j<=4 comes from the supplied full low exit. With s<=j, these imply s<j, hence s+1<=j<W before any following Q/H/P/U/V map is used. The same context supplies P=W+1 for H/P room. The proof also covers the physical endpoint s+1=W-1; successor carry queries are still within their widths.

Once the actual next G is at most4, any s+1<j contradicts the original before clause, which requires GrowingCoupledNineAt there. Therefore the original j=s+1. The code rewrites the supplied entire low-exit record to that position; it neither selects another exit nor reconstructs a weaker surrogate.

Full TrueUVAt is obtained at the same physical position from the original U/V admissibility, terminal-zero carries 和 full U->V->Q maps. H6FollowingAt retains that actual U/V record, all four genuine H/P inlets 和 the full correlated port record. It is not cast into the older ReversedHLowAt domain.

## Variable-depth composition 和 exact contracts

reversed_h_exit_resolve_six returns old ReversedHExitData first. Its existing count, positivity, bound, complete walk 和 last step are destructured once 和 returned unchanged. The original terminal-low alternative is returned literally. The original H4 departure is returned with its same full record. Only the H6 alternative gains i+count+1=j 和 the exact following record. Its beforeTail is a restriction of the original before.

The final generic theorem has the exact22 parent binders, calls the parent once on those arguments 和 returns the whole parent result first. There is no added caller age/width/history premise, raw17 wrapper, Actual endpoint, chosen return or universal count bound.

The sole direct import is c3ed. Five private physical helpers are exact literal copies with their source owner recorded. Every public definition body, theorem binder/result 和 source axiom query is audited. Namespace opens precede the first own examples, the actual recursive carry owner is DecimalDigits.carry, 和 all inherited parent audit bytes are preserved. The exact forward/backward full-audit inverse closes.

## Reproduction 和 qualification

The independent checker closes2,200/2,200 source/DATA comparisons, supplemented by38 independent mathematical/contract/scope topics. The selected author1,313/1,313 report reproduces byte-exact. The original1,312/1,313 report also reproduces byte-exact with its exact original HISTORY role, reconstructed by removing only the later checker_correction field; its complete bytes match the identity already recorded in the original report. This reconstruction does not claim original standalone Git publication.

The original sole failed observer check looked for the H15 g equation in the proof body. That full equation is in the theorem type 和 the proof closes it with omega. The selected observer tests that actual type. Source 和 audits are unchanged. The unpublished draft's index rewrites 和 later safer simp-only form are both retained by the author history, without a fabricated compiler event.

No Lean elaboration, native gate, evaluated axiom output, provider proof, host action, enumeration or ref update occurred. Whole-cone native readiness 和 actual196 closure remain separate. H4 remains open; the H6 continuation is narrowed to the original immediate low exit.
