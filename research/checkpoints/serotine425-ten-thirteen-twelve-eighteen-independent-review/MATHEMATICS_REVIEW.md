# Fixed811a whole-source/API review

## Outcome

No source/API blocker was found in the complete fixed candidate. Status is SOURCE_API_PASS_NATIVE_PENDING. The source and imported audit remain byte-for-byte unchanged. This review does not run Lean or grant native acceptance.

## Exact history

The target is an actual canonical orbit196 row D at clock k and width W, with exterior [10,13,12,18] and W>=5. The theorem retains all four canonical predecessors, their admissibility, every width update, and the four complete pointwise column joins.

| Row | Actual clock | Width | Exterior | Low carries0..4 | Reflected carries0..4 |
|---|---|---|---|---|---|
| P | k-1 | W | [5,6,16,8] | [0,0,0,1,0] | [0,0,1,0,1] |
| Q | k-2 | W | [2,13,7,14] | [0,0,1,0,1] | [0,1,0,1,0] |
| R | k-3 | W | [1,6,13,16] | [0,0,0,1,1] | [0,0,1,1,1] |
| S | k-4 | L=W-1 | [10,5+9a,8+9b,8+9c] | [0,1,a,b,c] | [1,a,b,c,t] |

Each of a,b,c,t is at most1. The three first predecessors are nongrowing; S grows to R. The proof never substitutes an unrelated locally feasible row for an actual predecessor.

## Incoming alternatives

The existing first/second-column obstructions force nongrowth for [10,13] and [2,13]. The new [5,6,16] proof excludes growth using the second-cell relation p1=1+9a: its delayed third contribution is at most2, and its other remainder is at most9. Outer1 at [1,6,13,16] forces growth. The exact third and fourth quotient/emission equations give8+9b and8+9c, including their low carries. All binary cases remain in the source; no separate scalar census was executed.

## Physical boundary cases

For the oldest growing row, reflections exclude L=4 and L=5. At L=6, reflection of positions2 and3 gives b=c, while the carry overlap gives t=a. At L=7, central parity gives c=0, with t=b. At L=8, the identical carry index gives t=c. The public physical theorem and both actual endpoints retain these clauses. Its reflected carry-vector goal uses an explicit change before rewriting hg, avoiding substitution through let-defined reflected carries.

## Width8, width9, and the fifth column

Width8 is excluded on the SAME first predecessor P: its low carry4 is0 and its reflected carry W-4 is1, which become one index.

The target fifth column is at most17 by the retained P cell at index4, using low0/high1 and the complete P-to-D join. This directly reuses the literal ecc517 paired-cell bound.

For W=9, L=8. S has reflected positions3 and4 equal to8+9c and low carry4=c. Both fourth-index emission terms are8, so the SAME R fifth column is16. Q's retained reflected carry W-4=0 gives Q4<=9. R's fifth cell has input16 with low1/high1, so the SAME Q4 must be at least13. This contradiction uses the full S-to-R and R-to-Q joins and the retained Q carry; it cannot be obtained by mixing independent local profiles.

The result retains width7. There is no claim that this row occurs, or that every such row is impossible.

## Clock bounds

The standalone actual [1,6,13,16] theorem keeps S@(k-1), yielding W>=7 and k>=6. The full history uses S@(k-4): L>=6 yields k>=9, and W>=10 implies L>=9 and k>=15. Small Nat-only lemmas isolate these deductions from the larger existential history. All four adjacent strict-clock facts remain in the conclusion.

## Provenance and validation

All45 declarations were inspected:42 private and3 public. Twenty helpers are literal321326 donors and three are literal ecc517 donors. Their sealed genuine reports are included and reused without old-suite execution. Only Foundation and Prefix are actual Lean imports. The reviewer's earlier Task42 utility authorship and prior321326 review are disclosed; neither counts as independent construction of this candidate.

The fresh checker authenticates whole sources, all four type maps, all imported callers, actual Git identities, donor bodies, documentary binding frames, and the inspected full-history interfaces. These structural checks supplement manual mathematical inspection and do not replace Lean elaboration or the axiom audit.
