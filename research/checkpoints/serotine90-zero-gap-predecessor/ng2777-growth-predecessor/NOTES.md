# Growth 2,7,7,7: exact actual four-column source profile

Status: complete Lean source, source-only/uncompiled. No native invocation, kernel replay, artifact payload acquisition, ref mutation, or acceptance claim.

## Scope 和 saved source

Root allocation: `p196-r90-2777-growth-four-column-profile`, fence1, announcement7410 after the bounded ownership question7409. The scope is the necessary four-column profile only.

- Module: `P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor`.
- Sole import: accepted `P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor`, exact source `f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729`, original NG3/3/3 run51775428889.
- Complete source: `634177db8203ee8a4c7de510bac45a0fd01c1997`, 5,301 UTF-8 bytes, 133 split lines.
- Exact public type: `95424f783b1c7152cef6b4f6fa8be389f0e39c55`.
- Substantive three-helper partial: `05da7e827b81d73f691a1cdbfbf520afec7ca273`; the complete source retains that prefix byte-exactly.
- Ordered single audit: `two_seven_seven_seven_growth_predecessor_entry`.
- Local options: autoImplicit false, Elab.async false, maxRecDepth100000, maxHeartbeats2000000.

## Public claim

For the SAME admissible source q at width L≥4, actual terminal carry1, 和 literal actual successor coefficients 2,7,7,7 at positions0,1,2,3, write ri=carry q(L−i). The conclusion is the existing public PrefixCarryProfile:

| Source coefficients | Actual low carries at cuts1..4 | Actual reflected carries |
|---|---|---|
| 11, 5+9*r1, 2+9*r2, 5+9*r3 | 1, r1, r2, r3 | r1, r2, r3, r4 |

The theorem has no independent inlet choices. Every ri in its conclusion is literally carry q(L−i); the final reflected cut remains r4. It adds no predecessor-existence, earlier-history, centre-separation, actual196, or deeper branch-exclusion assumption. It is a necessary profile, with no converse or realization claim.

## Exact arithmetic

Let li=carry q i. Foundation's actual overflow outer identity gives 2+10*l1=q0+1. The actual folded backward quotient at position0 gives (q0+r1)/10=1. Admissibility gives q0≤18 和 r1≤1, hence9≤q0. These facts force l1=1 和 q0=11; this is private outer_two.

For an interior position i, the accepted exact emission is:

`7 + 10*(l_(i+1) + carry q(L−i+1)) = q_i + q_(i−1) + l_i + carry q(L−i)`.

The +1 on the reflected outgoing index is essential. The source proof separately normalizes L−1+1=L, L−2+1=L−1, 和 L−3+1=L−2. At each step the preceding result identifies l_i with that same preceding reflected carry p. If the preceding coefficient is (7−k)+9*p, the emission reduces by ordinary linear arithmetic to q_i+r_i=k+10*l_(i+1). Private shifted_seven proves exactly this identity under k≤7, so truncated subtraction is justified.

The SAME current backward quotient is r_i=(q_i+r_(i+1))/10. Private select_from_high combines that quotient with q_i+r_i=k+10*l_(i+1), k≤9, 和 the actual binary carry bounds. Its only split is the actual r_i=0/1. If r_i=0, the quotient yields q_i≤9, forcing l_(i+1)=0 和 q_i=k. If r_i=1, r_(i+1)≤1 yields q_i≥9; the linear identity with k≤9 forces l_(i+1)=1 和 q_i=k+9. Thus q_i=k+9*r_i 和 l_(i+1)=r_i.

The three specializations are:

| Position | p | k | Preceding coefficient | Result |
|---|---|---|---|---|
| 1 | 1 | 5 | 11=(7−5)+9 | q1=5+9*r1, l2=r1 |
| 2 | r1 | 2 | 5+9*r1 | q2=2+9*r2, l3=r2 |
| 3 | r2 | 5 | 2+9*r2 | q3=5+9*r3, l4=r3 |

The public proof ends with the explicit twelve-field constructor: four coefficient identities, four low-cut identities, 和 four reflexive equalities for the retained actual reflected cuts. It never substitutes a guessed reflected digit or an unrelated edge.

## Exact imported APIs 和 width boundary

Foundation source `8a865176625283648a8a20dd2411ed77670eb0a2` was read at the definitions/theorems used:

- DecimalDigits.carry_bounded, line554: coefficient bounds below L give all actual carry bounds through L.
- FoldedDecimal.next_column_overflow_outer, line1206: actual terminal1 gives the outer emission equation.
- FoldedDecimal.next_column_overflow_interior, line1220: actual positive interior i<L, source symmetry 和 terminal1 give the delayed reflected equation.
- FoldedDecimal.folded_carry_transition, line1241: forward quotient 和 backward reflected quotient for the SAME symmetric source.
- Admissible, line1520: coefficient bounds 和 finite symmetry have the projections used by the proof.

The backward expressions L−1−i become L−(i+1) by Nat.sub_sub for i=1,2,3. The width premise4≤L supplies all three interior bounds 和 low cut4≤L. The proof does not assume these positions lie strictly before the centre, so the boundary L=4 is retained without an extra premise.

## Verification 和 limits

Eighteen author structural checks passed: sole accepted import, one public theorem/audit, three private helpers, exact terminal/width/output premises, actual reflected variables, four backward calls, one outer call, three interior calls, explicit +1 normalization, exact twelve-field construction, preserved partial, local2M, 和 absence of sorry/admit/native_decide. These are source/interface checks, not a Lean execution.

Zero received the full immutable source for independent mathematical/API review. No controller is authored here; native custody 和 activation remain root-owned. No finite inverse census or unrelated word computation was performed.
