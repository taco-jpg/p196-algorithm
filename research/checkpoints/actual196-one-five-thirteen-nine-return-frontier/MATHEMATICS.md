# Task42 — the exact actual [1,5,13,9] return

## Verification status

All eight statements 有 complete Lean source 和 expanded imported audits. Current source core:8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f. Status:SOURCE_ONLY_UNCOMPILED. Current author checks are structural 和 arithmetic consistency checks, not an independent source/API review or a successful Lean build. P196 remains undecided.

The source imports only Foundation, PrefixObstruction 和 FiveTwoNineReturnFrontier. Its minimal unaccepted transitive closure is Task19, Task26 和 Task42: three modules 和 fourteen full endpoints. The source/API genuines for Task19 和 Task26 are retained without replay. Task27 和 Task37 contribute literal private helper bodies; their whole modules are not imports.

## Incoming bounds 和 cuts

For an admissible incoming array with output prefix[1,5,10], the fourth output is at most16. Outer1 forces the growing branch. Its source begins10,4+9a,6+9b. The reflected contribution to the fourth output is(6+9b+c)%10≤7, 和 the other remainder is≤9. The actual lift takes the actual canonical predecessor, with its full column join.

The physical prefix[10,13,18] is impossible. The shared first-three-cell proof handles[10,4+9a,18] witha≤1. Its growing branch is excluded by the existing literal helper. The nongrowing third cell forcesa=0 和 source[5,2,9]. Takinga=1 yields the cut; the actual lift again uses the actual predecessor.

The actual[10,4,9,0] cut preserves SAME canonical nongrowing predecessors, each with the target width:

| Row | Preceding prefix | Low carries0..4 | Reflected carriesL..L−4 |
| --- | --- | --- | --- |
| [10,4,9,0] | [5,2,4,10] | [0,0,0,0,1] | [0,0,0,1,0] |
| [5,2,4,10] | [2,11,1,15] | [0,0,1,0,1] | [0,1,0,1,0] |
| [2,11,1,15] | [1,5,10,17] | [0,0,0,1,1] | [0,0,1,1,0] |

The last actual row contradicts the new fourth≤16 bound. The first growing alternative is checked separately: incoming10/4/9 would 有 source9/14/(4+9a), whose reflected fourth contribution is≥3, incompatible with fourth0.

The actual[10,4,18,0] cut preserves SAME nongrowing[5,2,9,0], then[2,11,4,0]. The latter admits no incoming branch. Its growing branch is excluded by the existing small-third helper. The nongrowing third cell produces low carry1 和 reflected carry0, for which fourth output0 is impossible. In the intermediate[5,2,9,0] inverse, the third4/9 wrap is retained until the fourth-cell equation excludes the9 branch. The proof never assumes that a projected row occurs in orbit196.

## Exact growing selection

For an actual row[1,5,13,9] at(k,W), W≥5, the source first derivesW≥8 from the target's symmetry 和 central parity. The SAME growing predecessor 有 generic prefix

[10,4+9a,9+9b,9c],

witha,b,c,t≤1, a≤b, c≤b 和 c≤t. The low carries are0,1,a,b, 和 the reflected bits area,b,c,t. All bits remain until the actual cuts.

- a=1 forcesb=1 和 actual[10,13,18], excluded above.
- b=0 forcesc=0 和 actual[10,4,9,0], excluded above.
- c=0, afterb=1, forces actual[10,4,18,0], excluded above.

Thereforea=0,b=c=t=1. The SAME growing predecessorp at(k−1,W−1) 有 prefix[10,4,18,9], low carries[0,1,0,1,1] 和 reflected carries[1,0,1,1,1]. IfW=8, its width is7 和 its central column9 is odd, contradicting admissibility. The public incoming theorem includesW≥9.

## Complete SAME-history return

The final endpoint retains the entire1073-byte incoming type 和 adds the complete earlier history by an exact2908-byte type extension.

| Witness | Literal clock | Width | Prefix | Low carries | Reflected carries |
| --- | --- | --- | --- | --- | --- |
| p | k−1 | W−1 | [10,4,18,9] | [0,1,0,1,1] | [1,0,1,1,1] |
| q | (k−1)−1 | W−1 | [5,2,9,4] | [0,0,0,0,0] | [0,0,0,0,1] |
| r | ((k−1)−1)−1 | W−1 | [2,11,9,1] | [0,0,1,1,0] | [0,1,0,0,1] |

Every witness retains Canonical at its actual orbit clock, Admissible, its overflow, nextWidth, the full all-index column join, 和 strict adjacent clock inequalities.

The final step calls the existing complete1906-byte Task26 interface with its eleven arguments, at clock((k−1)−1), widthW−1 andv=0. The entire conclusion remains, including the original wrapped alternative withs=0 andv=1; after specialization that alternative contains0=1. The new conjunction adds onlys=1 to select actual[2,11,9,1]. TYPE_EXTENSION.json records the whole supplier type, whole conclusion, simultaneous capture-avoiding substitution, whole incoming parent 和 exact inverse.

The terminal[2,11,9,1] row is not excluded here. Its predecessor 和 any finite-family clock descent remain separate obligations. No full-row realization, orbit occurrence, universal induction closure or P196 resolution follows from fixed-cell arithmetic checks.

## Reproducibility 和 provenance

AUTHOR_INPUTS.json contains complete current source/audit/API, the original four-endpoint partial source, twenty-eight literal helper declarations, twelve full ordinary references, complete direct 和 transitive interfaces, the exact type extension, 和 eight already-stated fixed profiles. The checker evaluates those fixed cells only; it performs no scalar census or graph search. Every new mathematical statement 和 both incoming-width branches are represented in Lean.

The initial author checker197/1 used a nonexistent inventory-node count field. It was corrected to count the complete extracted raw type maps 和 to use the actual direct-import field. Current198/0 is separately recorded. No candidate source, audit or public type changed.
