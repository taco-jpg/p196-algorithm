# V3MovingCarryFailure: the attained phase14 carry obstruction

**LEAN-VERIFIED.** This package identifies the actual carry failure of the prescribed returned-state pairing from `V3MovingRecharge`. The neutral-channel formula cannot simply be repeated after this failure. The result does not exclude other invariant families, coefficient-changing channels, moving cuts, decimal Lychrel numbers, or196.

## Complete transitions to the obstruction

The phase11 right cap is the published exact repair `[1,6,6,4,3,3,6,5,2]`; the left cap is the published `V3MovingRecharge.PostLeft.left 7`. Those sources have actual opposite carries.

`AfterRepair.complete_splice` supplies the entire original phase11 splice for every neutral length q. Its computed phase12 left cap is `U12++[6,16,3,4,13,13,9]`. The computed phase12 caps remain opposed.

`Left.complete_steps` reuses that first splice and proves the complete original phase12 and 13 splices with the exact computed right caps. Each individual even source has one more neutral coefficient than its output; the count is not silently held constant.

## Actual equal inlets at phase14

For the resulting phase14 caps L and R, `Left.phase14_equal_inlets` proves

\[
\operatorname{lowCarry}_{14}(L)=0,\qquad
\operatorname{highCarry}_{14}(R)=0.
\]

Their sum is0, so the opposed-carry premise of the existing neutral9 transport theorem fails. For every q≥0, `Left.phase14_normalizations` proves that both complete normalization directions retain literal `9^q` between their computed cap digits. The proof identifies the failed actual premise; it does not replace it with an independently chosen carry.

No actual neutral-channel continuation beyond phase14 is asserted. The ordinary reverse-and-add orbit still exists, and its later behavior remains unsettled.

## Conditional right-side factorization and ledger

`Trace` retains one deterministic right-cap recurrence from the selected repair to the next common24-phase background. It is not a candidate or parameter search. Every one of its17 selected cap-output factorizations is checked as a literal Lean equality:

\[
\operatorname{capNext}(R_n)\mathbin{++}\operatorname{capPort}(R_n)
=9^{e_n}\mathbin{++}R_{n+1}\mathbin{++}V_{n+1}^{r_n}.
\]

No generic correctness premise about the trimming helper is used. For phases11..27, zero inner trims occur at17,22,26; other selected trims equal1. Three neutral coefficients are emitted at21 and one at25. No trim2 refund occurs in that selected right-side path, and its phase28 cap differs from phase4 R2. The exact24-step conditional right/centre ledger from phase4 is short two V tiles.

These later right-side facts do **not** constitute a whole trajectory: the actual paired neutral construction already loses opposition at14. They diagnose this proposed refund schedule, without giving a survival result or a global no-go.

## Verification

Three Lean4.19 modules expose18 endpoints. They import the published PostLeft/PostConversion modules and shared bounded-word helper. Root reviewed the actual-source conditions, the distinction between full splices and right-only factorization, and each ledger's finite scope. Public namespace adaptations were compiled and independently replayed with the official version-matched checker, on one CPU with an8GiB limit. Every endpoint has only permitted standard axioms.

The unmodified repository gate `python3 tools/verify.py --changed 67a9d9ee8692f7e6f700e92b135c5784528cbca7` completed **ALL CHECKS PASSED**: three builds, three fresh official independent kernel replays, and 18 permitted-axiom endpoint audits. It used one CPU, an8GiB limit,69.529 seconds, and 876696KiB peak child RSS.
