# Task21 four-wrapper compatibility repair

The public statement remains: for an actual canonical orbit-196 row of width W >= 5 with first three column sums [10,13,5], the fourth column sum is at most 8.

The existing three nongrowing predecessor argument is unchanged. Three private carry-equals-zero proofs and the public upper-bound proof now use a decidable split on their original goal, an immediate positive branch, and the original contradiction proof under the negative branch. All original theorem hypotheses, raw public types, same-witness clock/width/join facts and imported audit are literal. Only four wrapper bodies change, adding300 UTF-8 bytes.

This fixes the four recorded by_contra compatibility sites in source. It is not a new proof claim and not a measured compile result. Distinct current source review and first native compile/kernel replay/full-type imported audit remain pending. The fixed seven-module native batch is unaffected. P196 remains UNDECIDED.
