# Actual ThreeFourFour exclusion and SixEightNine growth selection

The paired Lean candidate has two public propositions. At original196 time k ≥ 7, a canonical row of width W ≥ 5 cannot have folded prefix [3,4,4]. Consequently, at time k ≥ 8, a canonical row with prefix [6,8,9] must have a growing predecessor. That predecessor is the SAME original196 row at k−1, with prefix [15,2+9*a,7+9*c], low cuts [0,1,a,c], and reflected cuts [1,a,c,h]. The three retained cuts are actual carries and are individually at most one.

These are source-only propositions pending independent source review and native verification. They exclude only the nongrowing incoming arm of the b=1 TwelveSeven branch. They do not exclude the surviving growing arm, either b=0 case, or assert that any listed row occurs.

## Complete same-history chain

Every transition below uses the accepted Foundation canonical predecessor interface, with the exact nextWidth equality and complete nextColumns join to the current row. Nongrowing steps preserve width. Growing steps reduce the predecessor width by one.

| Row | Original time | Width | Folded prefix | Clock from that predecessor |
|---|---:|---:|---|---:|
| A | k | W | [3,4,4] | — |
| B | k−1 | W−1 | [12,1+9*a,3+9*c] | 1 |
| C | k−2 | W−1 | [6,5*a,11−10*a+5*c] | 0 |

A nongrowing predecessor of A would begin [1,12]. The accepted Actual196OuterOneGlobal theorem applied to that SAME canonical predecessor requires its second folded coefficient to be at most ten. Therefore A's predecessor is growing. The local quotient and emission equations give B, including both independent bits a and c. Outer coefficient twelve then excludes growth into B and determines C.

### The a=0 branch

C has prefix [6,0,11+5*c]. Growth into a six-headed row emits a second coefficient at least five, so its zero second coefficient forces a nongrowing predecessor D0=[3,0,5+3*c]. Growth into a three-headed row emits a second coefficient at least two, so the next predecessor is also nongrowing: E0=[1,10,2+c].

The exact source times are k−3 and k−4, with width W−1 preserved. Applying accepted Global to the SAME E0 gives 10 ≤ (2+c)+2. Since c ≤ 1, the right side is at most five, a contradiction.

The low1/high0 cell used in the last pullback retains the coefficient-nine wrap corner. That corner emits nine, while this branch requires five or eight; it is rejected by its exact emission equation, not omitted.

### The a=1 branch

C=[6,5,1+5*c]. A growing predecessor would have second coefficient nine and the corresponding reflected cut zero, forcing the delayed third contribution to be nine. The target third coefficient is at most six, so growth is impossible. The exact nongrowing predecessor is D1=[3,2,10+3*c].

A nongrowing predecessor of D1 would begin [1,11], which violates accepted Global. Its growing predecessor is therefore E1=[12,9,3*c]. The next two steps are forced nongrowing and give F1=[6,4,10+c], then G1=[3,2,5].

| Row | Original time | Width | Low cuts | Reflected cuts |
|---|---:|---:|---|---|
| D1 | k−3 | W−1 | [0,0,0,1] | [0,0,1,1−c] |
| E1 | k−4 | W−2 | [0,1,1,0] | [1,0,0,h] |
| F1 | k−5 | W−2 | [0,0,0,1] | [0,0,1,c] |
| G1 | k−6 | W−2 | [0,0,0,0] | [0,0,0,c] |

G1 has positive time because k ≥ 7. A nongrowing predecessor would begin [1,11] and violate accepted Global. A growing predecessor has outer coefficient twelve and second coefficient nine, with the exact low/reflected cuts forcing a delayed third contribution of nine. It cannot emit G1's third coefficient five. The last actual predecessor is at time k−7; no earlier-time assumption is needed.

## Width obligations

The canonical predecessor interface requires current width at least five. Each nongrowing step preserves this bound. The first growing predecessor initially has width at least four. If its width were four, symmetry would identify 1+9*a with 3+9*c, impossible for bits a,c. Thus B has width at least five.

The second growing predecessor E1 likewise initially has width at least four. Width four would identify its second coefficient nine with its third coefficient 3*c, again impossible. Thus E1 also has width at least five before the following canonical predecessor calls.

The public SixEightNine selector derives its predecessor width at least five by the analogous reflection contradiction 2+9*a ≠ 7+9*c. None of these derived bounds is added as a stronger caller premise.

## TwelveSeven interface

The accepted f42487 TwelveSeven theorem returns a SAME-width nongrowing predecessor [6,3+5*b,9+5*e], with e ≤ 1 and b+e ≤ 1. If b=1, then e=0, so that predecessor is [6,8,9]. At TwelveSeven target time K ≥ 9, its predecessor time K−1 meets the new selector's eight-time guard. The new selector then gives the SAME original196 row at K−2, one width smaller, with the full growing [15,2+9*a,7+9*c] profile.

This packet does not add a separate composed caller or alter a frozen native selection. The older c7c287 BitSelection source remains source-only; acceptance of the different 6530529 FourteenThreeEight module does not upgrade it.

## Reuse and verification

The source directly imports only accepted Foundation and Actual196OuterOneGlobal. Their original object/import closure already includes accepted OuterOneThreeColumnImage. Thirteen private declarations are copied exactly and credited in REUSE_AND_DEPENDENCY_BINDINGS.json. The immediate c7c287 donor is not assumed to provide an accepted binary. Root reported original full2 acceptance of f42487 in run51951601528; no old proof was rerun here.

Twenty new scalar implications were checked over 3,192 bounded assignments, with 54 satisfying antecedents and no failures. The two additional scalar/helper proofs are simple head/floor deductions. This computation is neither a Lean acceptance nor an original196 occurrence search. R134 independently checked the complete symbolic chain, including both width boundaries and the x=9 corner, without claiming a genuine source review.

The final author checker has 53 passing static/API/reuse checks. An initial substring uniqueness test also counted names such as growing_head_three under growing_head; it produced two false checker failures while the global exact-name uniqueness check already passed. The corrected checker counts exact parsed declaration names. Both executions and the exact predicate correction are retained; the mathematical source did not change.

Both complete public propositions are copied literally into the imported audit, with nine arguments each. Their raw types and trimmed types agree exactly. Axioms printed by an actual native run, compilation, official replay, and imported audit acceptance remain pending.
