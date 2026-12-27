# Exact m4 continuation: finite calculation and pending physical bridge

## Scope
The input growth vector, in current-to-oldest row order, is
`[0,0,0,1,1,0,0,0,1,0,0,0,1,1]`.
It corresponds to w=0, r=0, s=1, t=1 among the selected fourteen physical rows.
The required current prefix is exactly `[11,11,0,0,0,0,11,11]`.
No 4194-prefix filtering, later15--18 rows, or orbit table is used by the finite calculation.

## Binary continuation
Every predecessor row uses the unchanged productStep/stepChoices relation.
The distinct complete fixed-prefix frontier counts are
8,64,152,528,3536,760,1524,992.
After the complete return word, allow each next current coefficient to be either0 or11.
The complete successor counts are2000,1244,1232,224,4,0.
Therefore no path in the finite evaluator emits all14 prescribed/allowed columns.
The last six symbols are independently variable, not a fixed sampled tail.

The source proof retains the SAME indexed p and xs throughout.
Its generic alphabet-membership induction proves coverage of every supplied productStep path.
Deduplication has a proved membership equivalence and changes no transition relation.
The Boolean finite theorem is still uncompiled.

## Width and next-palindrome premises
A generic physical attachment must preserve the old selected-row equations and the actual carries.
For this vector H+5=L. If the original nonfull hypothesis gives L>=16, then H>=11.
If H>=14, every source row has an actual column at indices0..13, and the next-palindrome criterion with outer coefficient11 supplies the six binary continuation coefficients.

Bare NonfullBAt has no next-palindrome or current carry1 hypothesis.
The existing actual_fourteenth_growth caller has both explicitly.
These premises must not be silently added to or removed from a theorem statement.

For an actual orbit196 caller with t>=105, an existing monotonicity/finite-seed width bound may imply H>=14 directly; repo_survey is investigating that exact public interface. This is not assumed here.

## Centre calculation
For H=11,12,13, the oldest centre occurs at cuts5,6,6 with an odd/even/odd middle.
Given one state's low inlet, centreDigits normalizes the unprocessed middle and requires its terminal carry to equal the same state's high port.
A growing row appends its stored reflected digit. The next folded middle is the resulting digit block added to its reverse.
The same operation is then applied through the remaining rows in reverse order.
All exact five-column and six-column frontiers reject every possible oldest middle [],[0],[2],...,[18].
The 64 first-two-column split computations independently reject all these middles and all binary tails.
The centre evaluator agreed with direct whole-word normalization on200 deterministic actual18-step histories; this is a computational check, not a proof of its canonical bridge.

The Lean file deliberately states centre rejection for this explicit evaluator only.
A generic actual-middle soundness theorem is still an independent proof obligation.

## Scope correction
The prior Short theorem nongrowing_W_five_zeros_impossible rejects the entire word11,11,0^5,11,11 at EXACTm5.
It is not an allm>=5 zero-run exclusion.
This new work concerns onlym4. It does not remove either001100 or001110 at all gap lengths.
P196 remains undecided.

## Verification
Source and full5 audit are remote at a863113075a7d6d767bd39e2cac33800ba2ee70f.
All actual source/type/audit bodies were recovered exactly from their immutable Git objects or whole added-file patches.
Independent source review is assigned to issue_frontier.
SAME actual-row attachment is assigned to repo_survey.
Strict compilation, official same-object replay, full-type audit and standard-axiom audit remain pending.
