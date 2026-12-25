# Fourth-column refinement of the saved deeper010a join

Status: new computational necessary-condition refinement; no Lean verification or physical existence claim.

Inputs are exactly the20 previously saved joined histories at3753eb1d3c6579768ae520c541851e870f7f6565, filtered-join.json blob a1c38ae5b41ae270eb1dd76e9a0f5e951f24a7fc. The earlier147 and future203 censuses are not rerun. The saved joins have10 rows and clock010100100. Their first7 rows have prefixes (7,4,9),(14,8,18),(5,13,17),(11,7,16),(2,9,14),(5,9,9),(11,9,9).

For each original row q and its saved actual-form high cut h3, low cut l3, clock g, append x=q3 in0..18 and one new boundary bit b at the fourth high cut. Require floor((x+b)/10)=h3. The next fourth coefficient is
- nongrowth: (x+l3)%10+(x+b)%10;
- growth: (x+l3)%10+(q2+h3)%10.
These are the next-column formulas specialized only at index3. The remaining first3 coordinates/cuts stay exactly those of the original join. Retain only final fourth<=9, the necessary small-column condition before a nongrowing palindrome step.

The exact new refinement expands9824 boundary assignments, rejects4976 high-cut mismatches and48 final-fourth violations, and retains268 cut-labelled paths across8 of the20 original links. There are46 distinct fourth-coordinate histories. The incoming1199 fourth coefficient is restricted to {4,5,6,7,9}; the earlier749 fourth coefficient is restricted to {2,4,6,8,9}. The bound at1199 is stronger than the isolated forward terminal constraint being separately checked by gate_prepare.

The actual carrier width must support index3. A physical Lean theorem must bind every row, actual width and actual boundary cut in this same sequence; overlap/centre conditions may further eliminate relaxed paths. The finite computation does not establish realization of any retained path. It does not assert that any integer belongs to the196 orbit, replace the full first-hit timing premises, or solve P196.

Saved work contains the complete refinement code, compact complete268-path output (original link index, all10 fourth coordinates and all9 new boundary bits), and literal derived support tables. Original first3 rows/stages are recovered by the pinned saved link index, not recomputed. Required next proof obligation is a Lean scalar recurrence theorem plus the physical folded-column adapter, with the existing six-step alignment reused after its original failure is diagnosed and repaired.
