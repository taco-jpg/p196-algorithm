# SAME mixed low-exit following-column restriction

Status: SOURCE_ONLY_UNCOMPILED. This packet adds two Lean modules. It does not establish an actual occurrence, exclude the complete u5=1 branch, replace an original premise, or authorize native execution.

## Selected source 和 full audit

- Raw: 03f040df1cae2d69c3e3651199611d8b32353c48.
- Actual: cf4e780339969309fe20ddbe4644bbba28a2f199.
- Public increment: d9f44d36b20ae6c12be405b6688e6f059f6974f0, 12 declarations / 93 arguments / 8 complete predicate-body examples.
- Full imported audit: 7ad3daaf4f7e731872aacd78d4611ffcb10f8888, 213 declarations / 1593 arguments / 117 complete body examples.
- Corrected inherited g3 audit: 7dd36627e4f8490294c5410b297de5505201755d, retained literally.
- Exact additive inverse: defb86370c43e76560592815146cc7f2a745db8c.
- Full API: 771697efb1675b96e7197eae706bd54d1d14f1a5.

## Generic physical input

Set j=i+1. The public raw theorem mixed_low_following_return assumes the SAME SameGrowingCoupledContext W P q h p g, i+1<W, 和 MixedLowExitState W P q h p g i. The context retains P=W+1, admissibility, the true growing q→h map, the true nongrowing h→p→g maps, full SourceGuard, 和 the original endpoint carries.

The low-exit state retains full NineLowExit, qi=7, gi=1 or2, true ordinary q(i+1)=0, true reflected q(W-i)=0, true ordinary h(i+1)=p(i+1)=1, 和 gi=2*carry h(P-(i+1))+carry p(P-(i+1)). The two reflected h/p inlet bits are not replaced by independent choices: gi=1 forces 0/1; gi=2 forces 1/0.

The theorem returns this complete state first. No occurrence of the selected state is asserted.

## True equations at the following column

Write H=hj, V=pj, G=gj, Q=qj. All cuts below are actual carry values of those SAME rows. The three private physical-equation helpers are literal copies from d5d0f38bacd751bf54667c0addaba97ffbaf5519. No inverse classifier or table is generated.

The growing q equation uses adjacent qi=7, ordinary qj=0 和 reflected q(W-i)=0. Together with the actual q quotient/backward equations, this gives 7≤H≤17. If H=x+7 with x≤8, FollowingQChoice records precisely:
- Q=x with both outgoing ordinary/reflected q cuts0; or
- Q=x+9 with both outgoing cuts1.

H=7 is stronger: the nominal high Q=9 branch would require an ordinary outgoing carry1 even though its incoming carry is0. It is impossible by the actual quotient equation, so Q=0 with both cuts0.

Full GuardedRColumn is obtained from the existing guarded_r_column theorem on the SAME g, with its complete SourceGuard. Its GuardedAlphabet is used at j. For G≥10, the true g low/reflected next cuts are1. The growing g equation yields Rj+10=G+gi+1, where R=nextColumns g P. The old exit supplies the true ordinary Rj=1.

## gi=1 branch

The true reflected h/p inlets are0/1. Backward h forces H≤9.

If H=9, the actual equations force h-next ordinary1/reflected0, V=9, p-next ordinary/reflected1, G=0, 和 FollowingQChoice 2 11.

If H≤8, then h-next ordinary0, V≥15, p-next ordinary1 和 G≥11. The true growing g equation gives Rj+10=G+2. GuardedAlphabet plus G≤18 leaves only G∈{11,12,17,18}. The complete port restrictions are:

| G | H | V | next h reflected | next p reflected | Q with its correlated q cuts |
|---|---:|---:|---:|---:|---|
| 11 | 7 | 15 | 0 | 0 | 0, cuts0/0 |
| 12 | 7 | 15 | 0 | 1 | 0, cuts0/0 |
| 17 | 8 | 18 | 1 | 0 | 1/cuts0/0 or10/cuts1/1 |
| 18 | 8 | 18 | 1 | 1 | 1/cuts0/0 or10/cuts1/1 |

These rows are necessary implications, not separately constructed physical witnesses.

## gi=2 branch

The true reflected h/p inlets are1/0. The actual equations give H≥9, h-next ordinary1, 和 V≤9. V=9 is retained explicitly: p-next ordinary1/reflected0 yields G=9. It is not discarded as a high-return case.

For V≤8, p-next ordinary0 和 G≥1. When G≥10, the true equation is Rj+10=G+3. GuardedAlphabet gives G∈{10,11,16,17,18}. When G≤8, both next g cuts are0 和 Rj=G+2; GuardedAlphabet leaves G∈{1,2,7,8}. G=9 remains separately. Thus the complete necessary set is {1,2,7,8,9,10,11,16,17,18}.

The high-return port restrictions are:

| G | H | V | next h reflected | next p reflected | Q with its correlated q cuts |
|---|---:|---:|---:|---:|---|
| 10 | 11 | 4 | 1 | 1 | 4/cuts0/0 or13/cuts1/1 |
| 11 | 12 | 5 | 0 | 0 | 5/cuts0/0 or14/cuts1/1 |
| 16 | 13 | 7 | 0 | 1 | 6/cuts0/0 or15/cuts1/1 |
| 17 | 13 | 8 | 1 | 0 | 6/cuts0/0 or15/cuts1/1 |
| 18 | 13 | 8 | 1 | 1 | 6/cuts0/0 or15/cuts1/1 |

The two ordinary h/p next cuts in this table are1/0. Low G alternatives are retained without inventing additional q/h/p restrictions.

## SAME supplied first return

For every supplied FirstGReturn P g i returnIndex:
- returnIndex=j iff 10≤G.
- returnIndex≠j implies i+2≤returnIndex.
- Under gi=1, returnIndex≠j iff G=0.
- Under gi=2, returnIndex≠j iff G∈{1,2,7,8,9}.

The forward direction uses the original first-return high coefficient. For the reverse direction, G≥10 gives the actual carry g(j+1)=1. If the SAME supplied return were later, its original firstness clause would force that identical carry0. No new first-return witness is selected.

## Actual supply from the unchanged Original9

retain_same_one_mixed retains the literal original binders:
(t P : Nat), (d p g : Nat→Nat), ht:110≤t,
old:ActualGrowingCoupledPredecessor t P d p g,
fourth:Next349FourthData P P (columnSum d P) p g,
start:NineBandAt P g 3.

It calls retain_same_one_three once. The complete old result is first, followed by its literal fields 和 the new conditional consequence. Its SAME w/W, v/V, u/U, r/M, a/L, canonical records, actual clocks, maps, membership, parent conclusions 和 PostReturn are retained.

The new branch is only q3=10, q4=17, q5=7, g5=1 or2. Existing u5=1-or2 allocation supplies u5=1 internally: its u5=2 arm forces q5=10, contradicting selected q5=7. Existing 8≤L 和 L+1=M=U=V=W supply6<W. The true quotient/backward equations supply the required ordinary carry q6=0/reflected carry q(W-5)=0 和 ordinary h6=p6=1. The retained seven arm supplies h5=15, p5=10+reflected h(P-6), 和 the exact mixed g5 formula.

The existing TenContinuationData is applied to the original k, returnIndex, low exit, all prior nine-band states 和 FirstGReturn. It gives k=2 和 FirstGReturn at5 for that SAME returnIndex. RetainedPostReturn is transported only by this k equality; every field remains.

At this actual index, returnIndex=6 iff g6≥10. If not, returnIndex≥7. The precise delayed sets are g6=0 for g5=1, 和 g6∈{1,2,7,8,9} for g5=2.

## Preserved boundaries 和 remaining obligation

Neither mixed arm is excluded. Immediate 和 delayed alternatives remain; no listed scalar tuple is promoted to a complete admissible word or actual196 occurrence. The prior q5=6/g5=9 branch is unchanged. The original196 conjecture remains open.

The generic theorem is uniform in the physical index. This packet does not apply it at7. An index7 caller must separately supply the exact true q/h/p inlet tuple 和 complete SAME context.

The next mathematical obstruction is the full continuation of the retained delayed alternatives, or their actual history restrictions, using the already retained complete guard 和 PostReturn. This packet does not claim that a local surviving alternative can be realized or must eventually contradict the center.

## Audit 和 verification status

The corrected section generator opens each source namespace before its first full-contract assertion. It reconstructs the selected public/full audits while retaining the corrected g3 parent literally. The audit includes every new public binder/result, each complete new predicate body, the full imported parent, 和 all213 exact axiom queries.

244/244 pure JavaScript text/API/body/inverse checks pass. The initial241/244 checker observation is preserved: one inherited Object.prototype constructor lookup altered a checker body-classification string, 和 one expected donor-field label referred to the older parent. Both are checker-only corrections; source/audit bytes remain unchanged.

No Lean parser, compiler, kernel, native proof gate, provider replay, fixture search, enumeration, ref change, or budget consumption occurred. This author assessment is not independent peer acceptance or native admission.
