# Actual [15,0,6] cross-high history and fourth12 exclusion

Status: SOURCE_ONLY_UNCOMPILED. This packet contains three public theorems and one complete history predicate in two new modules. It does not claim Lean elaboration, kernel checking, native replay, or a new accepted provider.

## Statements

1. `BTwoOneElevenTwoFifthBound.actual_two_one_eleven_two_fifth_upper` proves that an actual canonical row of own width at least6 with prefix [2,1,11,2,v] has v<=12.
2. `BFifteenZeroSixCrossHighReturn.actual_fifteen_zero_six_cross_high_history` retains five SAME actual predecessors of [15,0,6,12-4b,16-5b+u], with b,u<2 and own width at least6.
3. `BFifteenZeroSixCrossHighReturn.actual_fifteen_zero_six_twelve_high_impossible` excludes the two actual prefixes [15,0,6,12,16] and [15,0,6,12,17], with own width at least6 and no public time premise.

The two prefixes [15,0,6,8,11] and [15,0,6,8,12] remain represented by the history theorem. This packet does not exclude them.

## Same-witness history

All entries below are column sums of the particular canonical witnesses in the expanded predicate. The parameter a is the actual reflected fourth carry of the second predecessor; a<2. It is not an independently selected history.

| Row | Actual clock | Width | Exact first five column sums | Its map to the next newer row |
|---|---:|---:|---|---|
| Original | t | n | [15,0,6,12-4b,16-5b+u] | Caller |
| r1 | t-1 | n | [7,10,2,16-2b,(15-5b+u)/2] | Nongrowing |
| r2 | t-2 | R | [16,12,9,6-2b,1+(1-b)u+9a] | Growing |
| r3 | t-3 | R | [8,6,4,13-b,((1-b)u+9a)/2] | Nongrowing |
| r4 | t-4 | R | [4,3,2,6,10(1-b)+2a] | Nongrowing |
| r5 | t-5 | R | [2,1,11,2,15-5b+a] | Nongrowing |

The predicate retains R+1=n, R>=6, all five canonical witnesses, all five admissibility statements, every full nextWidth equality, every full map up to the actual width, all five terminal modes, all five heads, the actual a carry, and the last row's low fifth carry1 and reflected fifth carry0. Its 36 conjuncts are printed literally in the full audit. At R=5, the last low fifth carry1 would coincide with its nongrowing terminal carry0; this excludes that corner without adding a caller premise.

The first mode follows the existing head-above-ten theorem. The second uses the existing actual [7,10] growing predecessor result. The third mode follows head16. For the fourth, a growing head8 source has first column17 and the existing output bound forces the second output at least7, contradicting6. For the fifth, a growing head4 source has first column13; the exact minus-one balance fixes second9, low second carry1, and reflected second carry0. Its third output cannot be2.

The neutral-nine step in r3 is specifically the low0/reflected0 cell producing9. The accepted cell theorem gives source4 and its next reflected bit1; no generic neutral-nine alternative is discarded.

## New actual fifth bound

The actual [2,1,11,2,v] row is split by the mode of its SAME predecessor.

In nongrowing mode, the first four source columns are [1,0,15,10], with low fourth and reflected fourth carries both1. That source is actual. Its width5 corner is impossible by reflection of its second0 and fourth10, so its incoming growing witness has enough room for the fifth emission. Actual head1 forces that growing mode. The exact first four growing source columns are [10,9,5,5+9a]. In particular, the low carry after source9 is1; retaining it is necessary for source third5. The existing growing output bound at A=5 gives source fifth<=15. Substituting that bound into the original nongrowing fifth cell gives v<=12. The wrapped source9/reflected1/output0 case is retained.

In growing mode for [2,1,11,2,v], the first four source columns are [11,9,1,1+9a]. The existing growing output bound at A=1 gives v<=11. Both modes therefore satisfy the public bound12.

For b=0 in the five-row history, the SAME r5 fifth is15+a, hence15 or16. Its own width is at least6, so the new public bound applies at clock t-5 and yields a contradiction. For b=1 the fifth is10+a; the bound leaves both10 and11 possible.

## Dependencies and scope

The complete two-target graph contains127 project modules and195 project edges: all124 original provider rows are literal, c72 is one unchanged SOURCE_ONLY_UNCOMPILED pending parent, and the two new modules are targets. The standalone bound graph has126 nodes and194 project edges. No object identity or acceptance is supplied for either target or c72. The original provider authorities, source/object pairs, and qualification scopes are unchanged.

There is no dependency on Root's separate [15,0,6,17] source or its selected source successor. The thin actual-traversal wrapper is attributed to that existing interface; it calls the accepted previous-columns and admissibility APIs directly. Root originally suggested the broad cross-family direction and several intermediate prefixes. The complete five-column formulas, actual fifth bound, full witness attachment, audits, and new sources in this packet are authored in the issue_frontier lane.

The source-stage/imported/full query contracts are [1,0,1,1] for the bound and [3,0,3,3] for the history module. The pending c72 source retains its existing source-stage zero-query contract.

## Executed author checks

The supplied JavaScript checker passed1365 checks with0 failures. It verifies exact bytes, literal source/full/imported contracts, all36 predicate fields, five maps and clocks, private-name bindings,29 complete API bodies from11 consulted whole sources, all124 inherited provider rows, dependency order and reachability, and the source-only qualifications.

It also evaluates the eight stated b/u/a witness formulas in the original forward carry equations, retaining both final reflected fifth bits of the growing source. This is direct formula verification, not inverse-state generation or an orbit computation. A separate new nongrowing fifth-cell check retains the wrapped output0 case and confirms maximum12 under the newly proved actual source bound15. None of these checks establishes Lean elaboration or actual occurrence.

## Remaining obligation

The fourth8 pair has a full five-edge actual history ending in [2,1,11,2,10] or [2,1,11,2,11], with the retained final fifth ports. A further genuine actual restriction is required to exclude it. No unproved exclusion is folded into the predicate or the terminal theorem.
