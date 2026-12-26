# PaperX07SecondDivisors

**LEAN-VERIFIED.** At any actual X07 guard exit, a larger repunit divisor occurs exactly for the palindromic value `10^(2h)-1`, with exponent `2h` and multiplier one.
After a nonpalindromic exit, a larger repunit divides the second ordinary sum exactly when `h=3`, `k=4` and `q∈{965,884,713,632,551}`; the sums are `1494504` and `5549445=(10^4-1)*555`.
The target multiplier is unrestricted; the source is the ordinary guarded decimal integer, with no assumed recurrence or mirror-difference bound.
This covers the full divisor census in Sections 1–4 of the repaired [AgentY13FirstExitRepunitRigidity](../../../reports/dynamics/repunit-quotients/repunit-quotient-three-step-return.md), including all five converse inputs and quotient residue six.
Actual padded outer-pair stripping proves the all-width obstruction; it is not a finite width census.
Next-exit recurrences, predecessor exclusions, indefinite renewal and decimal Lychrel existence remain separate.
Lean: `lean/P196/Dynamics/RepunitQuotients/SecondDivisors/`; root `Main.lean`; 8 modules, 16 registered endpoints.
Registry: `lean/registry.d/dynamics/repunit-quotients/second-divisors/RepunitQuotientSecondStepDivisors.json`. [Proof map](../../../reports/dynamics/repunit-quotients/first-two-exit-repunit-divisors.md).
