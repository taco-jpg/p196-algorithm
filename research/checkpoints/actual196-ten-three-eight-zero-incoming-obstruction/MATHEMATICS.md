# Uniform incoming obstruction for [10,3,8,0]

Status: SOURCE_ONLY_UNCOMPILED. The Lean source 和 full imported audit are complete; native elaboration, independent source review 和 kernel acceptance remain pending.

## Proposed exact statements

For any admissible folded source p of width L≥4, the first four in-range nextColumns cannot simultaneously equal [10,3,8,0]. The physical endpoint is no_incoming_ten_three_eight_zero, with eight explicit callers.

For any Canonical (orbit196 k) d W with W≥5, columnSum d W cannot begin [10,3,8,0]. The actual endpoint is actual196_no_ten_three_eight_zero, with nine callers. Width gives k>0 through the accepted Foundation bound; the canonical predecessor 和 all-column equality are selected at the SAME k−1.

## Nongrowing branch

The first three scalar inversions force source coefficients [5,1,14], lower cuts [0,0,0,1], 和 upper cuts [0,0,1,0]. At column3 the lower carry is1 和 reflected upper carry0. The exact nongrowing cell equation cannot emit0 under the binary-carry bounds. The proof retains all transition equations through NgCell.

## Growing branch

Head10 forces source head9, lower carry1 equal0, 和 upper carry at L−1 equal1. Output3 then forces source coefficient1 equal13. Output8 permits coefficient2=4+9*b, with b binary. Its contribution to the fourth output is (4+9*b+c)%10, c binary, which is always at least3. Thus fourth output0 is impossible.

A preliminary coordination message incorrectly suggested that third output8 itself was excluded. It was corrected before source publication: all four growing first-three configurations are retained in AUTHOR_CHECKS.json. The contradiction is at output3 (the fourth column), not at the third.

## Relevance to the retained v1 frontier

The saved actual v1 nongrowing chain ends at [1,4,11,7+h]. In the h=1 branch, one locally allowed incoming family is [10,3,8,0]. This uniform obstruction removes that port once the SAME actual predecessor is attached. The attachment 和 the complete parent extension are the next ongoing source work; the current two endpoints already formalize the obstruction itself.

The original full-history frontier remains pinned at3f93996790fe920bc7fdab6058cb9e5b53b4d042. Root separately owns the [2,13,3,12] inverse and its [1,6,11,15] successor history. No duplicated investigation of that port is included.

All eleven private utilities are copied literally from the prior frontier. The only imported module is the accepted Foundation. Its proofs are reused through existing APIs; no accepted proof or finite orbit certificate was executed. P196 和 the uniform return remain unresolved.
