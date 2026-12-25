# SAME-history head74 third support

Status: source complete; independent source/API review 和 native verification pending. The paired source/audit snapshot is `504d9d302e1797146758dcceb954bb05c1871735`. The source is 7589 bytes; the audit is 1157 bytes. Neither public result has an accepted object.

## Exact contribution

`three_step_head74_third_support` starts with one admissible folded row `s,L`. If its SAME third iterate has first coefficients 7,4, the theorem derives width at least 5 和 third coefficient 9,17,or18. Its public premises contain no supplied initial-width bound, intermediate clock, inverse witness, terminal row, firstness, or saved-table membership.

`actual196_head74_third_support` applies that statement to the actual three preceding rows of a supplied canonical `orbit 196 t` with `3 ≤ t` 和 head74. Its conclusion is the same width bound 和 third support. It does not assert that any actual196 row has this head.

Both complete public types appear verbatim in `SOURCE_AND_TYPE_BINDINGS.json` 和 in the imported audit. The raw endpoint has five arguments; the actual196 endpoint has seven.

## Existing results reused

The imported `Head117FourthIncoming.head117_fourth_incoming_boundary` describes the immediate physical predecessor of heads18/74/78. Its exact head74 arm forces a nongrowth predecessor R with head3,12, actual cut `carry R (width R - 2)=0`, 和 actual cut `carry R (width R - 1)=1`.

The imported `OuterThreeTwelvePriorClockMatrix.two_step_head312_clock_matrix` applies to the SAME R after two transitions from the supplied initial row. It fixes the preceding head6,9 → 12,18 → 3,12, the nongrowth/growth clock, initial width at least4, 和 R width at least5. These two provider sources are reviewed but still native pending in their existing combined gate. Their statements are reused without reproof.

The existing seven-module provider closure is copied as metadata from the reviewed combined gate. Foundation/Prefix keep their original accepted context, the three support modules 和 OuterThreeBound keep their original standalone receipts, 和 RunAncestry keeps its precise compiled-import-cache provenance. No old proof is rerun.

## The new third-coordinate implication

Write V = `iterPairs s L 1`, R = `iterPairs s L 2`, Q = `iterPairs s L 3`.

1. Admissibility of Q excludes width1 by central parity: a sole folded coefficient cannot equal7. Width2 is excluded by symmetry because7 differs from4. Thus the existing fourth-incoming API receives its required width at least3.
2. The supplied Q head74 eliminates only the other returned boundary arms. The selected arm fixes R head3,12, its nongrowth flag, 和 its actual width-minus2 cut. The head312 matrix then fixes V head12,18 和 its growth flag, with V width at least4 和 R width at least5.
3. The low carry into V column2 equals1. Let `a = carry V (width V - 2)`, an actual bit. Growth emission at column2 和 the folded delay equation at column1 give
   `R2 = (V2+1)%10 + (18+a)%10`.
   Since a is0or1, the second summand is8or9. Therefore `8 ≤ R2`.
4. The SAME R high carry at width-minus2 is0. Folded carry transition at column2 identifies it with
   `(R2+b)/10`, where `b = carry R (width R - 3) ≤ 1`.
   Consequently `R2+b < 10`, so `R2 ≤ 9`. Combining the lower bound gives only R2=8or9.
5. The low carry into R column2 is1, fixed by head3,12. Nongrowth emission at the SAME column gives
   `Q2 = (R2+1)%10 + (R2+b)%10`.
   If R2=8, b=0 yields17 和 b=1 yields18. If R2=9, the zero quotient forces b=0 和 Q2=9. These are symbolic binary carry cases, not an enumerated trajectory table.
6. R is nongrowing, so Q width equals R width. The inherited R width bound supplies the exact conclusion `5 ≤ Q.width`.

The two high boundary cuts differ by one for a reason: the growth delay uses V width-minus2; the next nongrowth transition uses R width-minus3. Both refer to the named SAME physical rows. The complete API bindings record the normalization equalities, not independent Boolean inputs.

## Canonical 和 actual196 transport

A private wrapper chooses the canonical column sum of the starting number, uses `iterPairs_representation`, then uses `canonical_columns_agree` to identify the final width 和 coefficients0,1,2. Every coefficient equality is restricted to its genuine width. No claim about arbitrary values beyond a canonical row is used.

For the actual196 endpoint, the starting number is exactly `orbit 196 (t-3)`. Positivity gives canonical digits at that number. `orbit_add` 和 the explicit `3 ≤ t` prove that its third iterate is `orbit 196 t`. This transports one actual history; it does not search for an independent predecessor.

## First-hit interface

For a first-hit index T with the accepted bound `110 ≤ T`, the selected lane starts at actual time T-9. Hence T-9≥3. If a genuine preceding case analysis supplies canonical head74 there, the new actual196 endpoint supplies its required initial third support 和 width≥5 on that SAME row.

This removes the previously assumed third-support premise in that selected lane. It does not select final nongrowth, entry depth3, incoming head119, the middle100 clock, or the head74 branch among the earlier18/74/78 alternatives. Those remaining conditions are recorded separately in `FIRST_HIT_INTERFACE_MAP.json`. The canonical111 theorem itself remains native pending; only its finite-set prerequisites are accepted.

## Deduplication 和 original provenance

Saved R21 event5297, recorded in the original deeper-third-join argument at3753eb1d, proposed the support after three genuine predecessors. No identical full source implementation was located in the bounded source/interface audit. Root95 explicitly assigned this missing implementation to R140 while the precise R21 source question remains open in issue505/comment8067854834. An identical earlier implementation, if supplied, must be compared 和 reused.

This packet does not rerun the saved68/147/203/268/9728 computations, the accepted six-step third alignment, any old proof, any artifact validator, or any native command. Source confidence is separate from a future strict compile, official same-object replay, 和 full imported type/axiom audit.
