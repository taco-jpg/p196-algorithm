# SAME q_i=7 / g_i=3 low-exit return restriction

Status: SOURCE_ONLY_UNCOMPILED. No branch exclusion or actual occurrence is claimed.

## Exact result

The raw theorem three_low_following_return is uniform in the physical index i. It assumes the existing SameGrowingCoupledContext, room i+1<W, and ThreeLowExitState. That state retains the full NineLowExit, q_i=7, g_i=3, the actual q ordinary/reflected inlets0, and the actual h/p ordinary/reflected inlets1.

For j=i+1 it proves g_j≤10 and the full GuardedRColumn. For every supplied FirstGReturn P g i returnIndex, it proves
(returnIndex=j iff g_j=10), and returnIndex≠j implies i+2≤returnIndex.
It does not construct or replace a return witness.

Only under g_j=10 does the result assert h_j=16,p_j=14 and q_j=9 or18, with the exact correlated true carries. The q_j=9 arm fixes both next q cuts0; the q_j=18 arm fixes the next ordinary and outer reflected cuts1. Its deeper reflected bit remains unconstrained, as required by the true carry equation.

## Complete physical equations

Write Q=q_j, H=h_j, T=p_j, G=g_j and R=nextColumns g P.
Let c=carry q(j+1), b=carry q(W-j), alpha=carry h(P-(j+1)),
beta=carry p(P-(j+1)), gamma=carry g(P-(j+1)).
All are the existing true carry functions, with their bounded physical indices.

The growing q map gives H+10c=Q+7+b.
The true ordinary q transition gives c=Q/10, Q≤18 and b≤1, hence H≤17.
The reflected h inlet1 gives (H+alpha)/10=1, so H≥9. The ordinary h inlet1 then forces its next ordinary cut1.

The nongrowing h map is T+20=2H+1+alpha, hence T≤16.
Its reflected inlet1 forces T≥9, and its ordinary inlet1 forces the next ordinary cut1.
The nongrowing p map is G+20=2T+1+beta, hence G≤14.

The preceding low exit fixes carry g j=0, carry g(P-i)=0 and carry R j=1.
If G≥10, the actual ordinary and reflected g transitions both force the next relevant cuts1. The growing g equation therefore becomes R_j+10=G+4, so 4≤R_j≤8.

The complete SourceGuard, transported by the existing guarded_r_column theorem, gives LowGuard(R_j,1,carry R(P-j)).
Its R_j=9 arm is impossible. In the other arm, R_j<10 makes the actual remainder equal R_j, so
2R_j+1+carry R(P-j)≤9.
Together with R_j≥4 this forces R_j=4, G=10, and the reflected R cut0.
Consequently G≤10 in every case.

When G=10, parity in G+20=2T+1+beta forces T=14 and beta=1.
Then T+20=2H+1+alpha forces H=16 and alpha=1.
The q equation and the true reflected q recurrence give exactly:
Q=9 with c=b=next-reflected-q=0, or Q=18 with c=b=1.
The ordinary R recurrence at coefficient4 with incoming carry1 gives next ordinary carry0.

## The SAME supplied return

If returnIndex=j, the retained FirstGReturn record gives G≥10, so G=10.
Conversely, G=10 gives carry g(j+1)=1. If the supplied returnIndex were later than j,
its original firstness field would require carry g(j+1)=0. This contradiction
forces returnIndex=j. The original strict i<returnIndex supplies the lower bound
i+2 when returnIndex≠j.

This is an exact statement about the supplied first-return record. It is not a
statement that a first-return witness exists independently of the retained history.

## Original9 supply

The new endpoint retain_same_one_three has the same nine original binders as
retain_same_one_exit. It calls that parent once and retains its entire result first.
Its full expanded endpoint body also preserves every original field and the same
w/W selected by that call.

The pointwise enrichment retains TenOneExitAt first, then every old field with the
same v/V, u/U, r/M and a/L. No new canonical word or predecessor is chosen.

Inside the retained q3=10, q4=17 branch, q5=7 excludes the old u5=2 arm because that
arm already gives q5=10. Thus u5=1 is derived internally. The genuine u1/seven
ports give h5=15 and g5=2*carry h(P-6)+carry p(P-6)=3. Since both true reflected
carries are at most1, they are both1, and p5=11.
The true ordinary h/p transitions give carry h6=carry p6=1.
The old carry q5=1 together with q5=7 gives carry q6=0.
The reflected q transition gives carry q(W-5)=0.
The old low-exit implication supplies the complete NineLowExit at5.

The already retained a width8≤L and exact L+1=M=U=V=W give6<W.
No caller width or age premise is added. Applying the arbitrary-index theorem at5
therefore yields the new following-column data.

For each original supplied k and returnIndex, the retained TenContinuationData
gives k=2 and FirstGReturn at5 on that same returnIndex. The complete
RetainedPostReturn result is preserved, using only this k rewrite.
No before-run field, guard, center fact, canonical equality, FwdW3 membership, or
original first-hit premise is replaced.

## Scope and source checks

The original76 pointwise fields are reconstructed as78 fields: the whole old
predicate, all76 literal fields, and the new consequence.
The original31 endpoint fields become33 by the same construction.

The full192/1426/104-body parent audit is literal in the combined201/1500/109-body
audit. The new public increment is9 declarations/74 arguments/5 predicate bodies.
Both result-type lets have explicit semicolon boundaries.

All three private physical-transition helpers are literal copies of the reviewed
donor. The new source contains no decide, native_decide, solver enumeration,
fixture construction or membership computation. Ground dsimp proof tails use
the guarded <;> form. There is no ground rw followed by an unconditional decide.

The generic state and the endpoint remain uncompiled. The bound and conditional
ports do not exclude the g6=10 immediate-return possibility. q5=6/g5=9 and
q5=7/g5=1,2 remain outside this increment. The complete original196 claim remains open.

