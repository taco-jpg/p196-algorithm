# Further phase16 tail restrictions — preliminary argument

Status: mathematical work in progress. These implications are not yet Lean-verified. The full source `Terminal16BadFourCells.lean` is a separate completed source awaiting independent review and native verification. Nothing here establishes a complete A1 exclusion or an ordinary196 orbit result.

## Fixed setting

Use the original W20/scalarT240 `capsB width rows = true`, one independent `b = 0, 80, 160`, and the same actual rows and carries throughout. Write `Qt = rows.getD (b+t) []`, `Ht(d) = highCarry (b+t) Qt d`, and `Lt(d) = lowCarry (b+t) Qt d`.

The original A1 earlier-tail source yields `Q16.take7 = [17,p,q,r,s,u,v]` with `p in {2,11}`, `q in {5,14}`, `r in {1,10}`, and `s,u,v in {3,12}`. Actual14 has head17, clock1, advance0, and exterior low carry0. Actual15 has head8, clock0, advance0, and exterior low carry0. The accepted full stationary-nine obstruction is applicable to actual14; both its regular and dual versions require their exact target carry.

The completed two-five source excludes `p=2,q=5`. The completed bad-four source excludes `(p,q,r)=(2,14,10)` and `(11,5,1)`. Conditional on those source proofs passing Lean, the remaining four prefixes are `[17,2,14,1]`, `[17,11,5,10]`, `[17,11,14,1]`, `[17,11,14,10]`. A public composition theorem remains to be written and verified.

## Candidate restriction for [17,11,5,10]

Actual15 inversion gives prefix `[8,15,12,4]`, `H15(4)=1`, `L15(4)=0`. The actual14 equations give third14, fourth9, `L14(4)=1`, `H14(4)=0`.

If `s=12`, actual15 fifth16 and `H15(5)=0` force actual14 fifth6. The next actual15 coefficient would be1 or5, below the actual14 contribution, which is at least6. Thus the candidate consequence is `s=3`.

For `s=3`, actual15 fifth11, `H15(5)=1`, and actual14 fifth1 follow. Then `u=12` would require actual15 sixth15, above the maximum11 permitted by that actual14 fifth. Thus `u=3`.

The surviving corner has actual14 sixth9, `L14(6)=0`, `H14(6)=1`, but `H15(6)=0`. The dual stationary-nine lemma requires target carry1, so this corner must be retained. The next actual15 coefficient1 or5 is compatible with actual14 seventh11 or15. No complete exclusion follows here.

## Candidate restriction for [17,2,14,1]

Actual15 begins `[8,11,6,10]`, with `H15(4)=1`, `L15(4)=1`; actual14 third is3 or12 and fourth is7 or16.

If `s=3`, actual15 fifth11 with `H15(5)=0` gives actual14 fifth4 or13. `u=3` would require actual15 sixth1, below the minimum3, so `u=12`. This gives actual15 sixth5, `H15(6)=1`, and actual14 sixth1 or10. `v=12` would require actual15 seventh16, above maximum11, so `v=3`. The resulting actual14 sixth1 and seventh9 satisfy `L14(7)=0`, `H14(7)=1`, `H15(7)=1`, the exact dual stationary-nine obstruction. The candidate consequence is therefore `s=12`.

For `s=12`, actual15 fifth15 and `H15(5)=1` give actual14 fifth8 or17. If `u=3`, actual15 sixth11, `H15(6)=0`, and actual14 sixth3 or12 force `v=12` because `v=3` would require the next coefficient1 below minimum2. If `u=12`, both seventh choices remain possible in this partial analysis.

## Candidate restriction for [17,11,14,10]

Actual15 begins `[8,15,16,14]`, with `H15(4)=1`, `L15(4)=1`; actual14 third18 and fourth5 or14 follow.

If `s=12`, actual15 fifth15, `H15(5)=1` can only come through actual14 fourth5 and fifth9. This has `L14(5)=0`, `H14(5)=1`, `H15(5)=1`, an exact dual stationary-nine obstruction. Thus the candidate consequence is `s=3`.

Then actual15 fifth11, `H15(5)=0` give actual14 fifth6 or15. `u=3` would require actual15 sixth1 below minimum5, so `u=12`. The surviving actual14 fifth15 and sixth9 have `L14(6)=1`, `H14(6)=0`, `H15(6)=1`; the regular stationary-nine lemma requires target carry0, so this corner must be retained. Both `v` choices remain compatible.

## Candidate restriction for [17,11,14,1]

Actual15 begins `[8,15,16,10]`, with `H15(4)=0`, `L15(4)=1`.

If `s=3`, actual15 fifth1 and `H15(5)=0` give actual14 fifth0 or9. If also `u=3`, actual15 sixth1 and `H15(6)=1` give actual14 sixth1 or10. `v=12` would require seventh16 above maximum11; `v=3` instead forces actual14 sixth1/seventh9 with `L14(7)=0`, `H14(7)=1`, `H15(7)=1`, an exact dual-nine obstruction. Hence `s=3` should force `u=12`. In that branch actual15 sixth6, `H15(6)=0` give actual14 sixth6 or15; `v=3` would require seventh1 below minimum5, so `v=12`.

If `s=12`, actual15 fifth5 and `H15(5)=1` give actual14 fifth4 or13. `u=12` would require actual15 sixth16 above maximum14, so `u=3`. Both seventh choices remain possible here.

## Separate earlier-row observation

The actual12 moving edge followed by actual13 stationary edge appears to imply actual13 second at least4; the actual12 second choices are5 or14. This would remove actual14 second3 and7. This observation has not been formalized and is not used by the completed phase16 cuts.

## Remaining verification obligation

Every candidate restriction above needs exact scalar lemmas, adapters using original full rows, derived widths and actual carries, full source review, compilation, kernel replay and endpoint axiom audit. Preserve the surviving nine-corners with the opposite target carry. Do not replace these necessary constraints with a claim of a full-cap witness or a full A1 contradiction.
