# Same-word fifth-coefficient obstruction

Status: SOURCE_ONLY. One public theorem, one full imported example, one axiom query.
No compiler, native checker, verification registry, workflow, or branch activation
has been used for this packet. P196 remains unresolved.

## Exact statement

Module: P196.Actual196NongrowthAdjacency.OuterElevenTwoSevenEighteenFuture

Endpoint: canonical_1000_fifth_ne_eighteen

For the original Canonical n d L, assume 5 ≤ L, the exact four carry decisions
growth/nongrowth/nongrowth/nongrowth on its successive physical column rows,
Palindrome (step (step (step (step n)))), and initial column-sum coefficients
(11,2,7,18). Then columnSum d L 4 ≠ 18.

Every premise is repeated literally in ImportedAudit.lean.txt. The audit calls
the endpoint with those same arguments. There is no extra first-palindrome,
inverse-existence, predecessor, or separately selected graph-path hypothesis.

## Physical argument

Write Q = columnSum d L and S = nextColumns Q L. Suppose Q 4 = 18.

The actual low carries at indices 1,2,3,4 are respectively (1,0,0,1).
The bound on the actual carry at L−5 and four reflected carry transitions give,
in order, carry Q (L−4)=1, carry Q (L−3)=1, carry Q (L−2)=0,
and carry Q (L−1)=0. These are carries of this same Q.

The accepted overflow emission and reflected-delay identities then give the
five coefficients of S as (2,4,9,16,18). Reflection and centre overlaps at
width5 or other small widths remain literal; no disjoint-half premise is used.

Canonical growth transport gives the actual next canonical word of width L+1.
The original subsequent three nongrowth carry decisions and fourth-output
palindrome feed canonical_three_nongrowth_small, giving the actual small final
coefficient row required by profile_edgeB.

Five applications of profile_edgeB use the actual states at positions0 through5
of the same S and its successor. profileState_zero fixes position0 to0.
The existing finite two/four/nine boundary forces position3 to state5.
For a fourth symbol16, every resulting position4 state has outgoingB18=false,
contradicting the same actual fifth edge labelled18.

The two private finite statements use ordinary Lean decide. The first merely
packages the established boundary calculation; the new obstruction is the
fifth edge at this exact physical prefix. No path realizability claim is made.

## Accepted APIs reused

Direct import only:
P196.Actual196NongrowthAdjacency.Incoming1000Prefix

Actual-profile and canonical APIs are from the accepted carrier:
https://github.com/taco-jpg/p196-algorithm/commit/b1483a877a90c6869cb7e2b7410152e7ef248c65

Names:
- NormalizationBridge.admissible_next
- NormalizationBridge.canonical_admissible
- carry_bounded
- folded_carry_transition
- folded_delay_update
- next_column_overflow_outer
- folded_emission_overflow
- profileState, profileState_zero, profile_edgeB, edgeB_masks
- canonical_next_overflow
- canonical_three_nongrowth_small

The five-position physical proof follows the already accepted whole-word
transport structure preserved at:
https://github.com/taco-jpg/p196-algorithm/commit/1ffa354797371d1801d2a37cb6f1c2e74d533f7c

No accepted source is changed. The original branch-dependent backward scalar
argument, incoming lower bound, and composite actual196 exclusion are outside
this packet. No native acceptance is claimed before a real verification run.
