# Same-history prior-clock classifier for outer coefficients(11,9)

Status: generic physical core prepared as excluded, UNCOMPILED Lean source. Native verification is pending. No StrongEntryProfiledRun wrapper or original196 exclusion appears in this packet. Root95 retains the manager79/4024 assignment and claim p196-actual119-three-preceding-clock-classifier-r95.

## Exact statement

Let U=q be any admissible finite pair word of widthL. Let T,R,Q be precisely iterPairs q L1,2,3. Assume Q0=11 和 Q1=9. No incoming terminal-carry clock is assumed.

The core derives3≤L together with the following necessary disjunction on the SAME rows:

| Actual terminal clock | U0,T0,R0,Q0 | T width | R width | Q width |
| --- | --- | --- | --- | --- |
| 000 | 1,2,5,11 | L | L | L |
| 010 | 7,14,5,11 | L | L+1 | L+1 |
| 100 | 11,2,5,11 | L+1 | L+1 | L+1 |

Every clock coordinate is the original recursive terminal carry of the relevant actual row. The statement introduces no independent inverse witness, arbitrary digits, substituted widths, or predecessor-existence assumption beyond the given three-step iteration. It is a necessary classification, with no converse claiming that every row satisfying a displayed outer pattern exists physically.

## Physical reduction

The private outer_equations proof bundles the existing Foundation APIs folded_carry_transition, next_column_no_overflow, next_column_overflow_outer, 和 carry_bounded. Their exact original hypotheses, including complete symmetry 和 true input width, remain intact. No new generic head map is proved.

For any actual source row r of widthN, write a=r0,b=carry r(N−1),g=carry rN. The imported equations give a≤18,b≤1,g≤1, g=(a+b)/10. If g=0, the emitted outer coefficient o satisfies o+10*(a/10)=2a+b. If g=1, it satisfies o+10*(a/10)=a+1. These equations involve the actual carries; no free carry choice is introduced.

Applying those facts to R→Q, output11 cannot be an overflow output. Thus its terminal carry is0 和 R0=5. For T→R, the actual nongrowth case forces T0=2, while the actual growth case forces T0=14. In the first case U→T is either nongrowth with U0=1 or growth with U0=11. In the second case an overflowing outer14 is impossible, so U→T is nongrowth with U0=7. The three widths follow from the original definition nextWidth after the corresponding actual carry equalities are established.

No even_no_overflow_inverse call is used, including on the neutral coefficient9.

## Short widths 和 centers

outer119_width_ge_four uses genuine Admissible conditions. Width1 would put odd coefficient11 at the center. Width2 would force the two distinct outer coefficients11 和9 to agree by symmetry. Width3 would put odd coefficient9 at the center. These contradictions retain actual center parity; no large-width approximation is made.

Therefore Q has width at least4. The three branches contain at most one growth, so L≥3. The000 branch in fact has L≥4 through its stated Qwidth=L equality.

## Public interfaces 和 audit

- outer119_width_ge_four: Admissible Lq plus q0=11,q1=9 implies4≤L.
- three_preceding_clock_classifier: Admissible Lq plus the two actual Q-head equalities implies3≤L 和 ClockCases qL.

ClockCases expands to the full three-way disjunction above, with all carries, heads, 和 widths written as actual iterPairs projections. The imported audit expands that predicate completely rather than checking a renamed or weakened proposition. Both source 和 audit contain two axiom queries.

The optional second-column correlation table is not part of this core. No Scalar2 dependency or duplicate scalar proof is introduced. Root owns the single canonical-row bridge plus its future StrongEntryProfiledRun wrapper, preserving every supplied original row. Neither bridge is duplicated here.

## Scope/novelty checks

Root searched OuterElevenClock,three_preceding_clock,prior_clock119 before assignment; manager79 identified the missing100 branch. This helper searched nongrowth_outer 和 overflow_outer_le with no indexed result; a head_data search returned unrelated W20 checker-specific facts. Exact Foundation/Prefix sources were read. The accepted automatic0006 theorem requires second coefficient11..14 and cannot specialize to9. Its separate source was inspected without duplicating its proof or changing its hypotheses.

The supplemental scalar-head check enumerates the tiny arithmetic relation already expressed by the imported outer equations. It finds the displayed three outer/clock patterns. It is a computation about those equations, not a generic decimal-control search, complete-word realization, or substitute for the unbounded Lean proof.

## Preservation boundary

Parent411262013f7d3d9c9ae8134b63919050575d7fd0 retains the accepted mixed9 witness7 and exact earlier continuation sources. This new directory remains excluded from the active Lean tree, registry, 和 workflows. It is NOT part of the current frozen prospective three-module/ten-endpoint cohort. No native process, branch-ref write, or main mutation occurred. Source limits are4000000 heartbeats 和100000 recursion depth. P196 remains unresolved.
