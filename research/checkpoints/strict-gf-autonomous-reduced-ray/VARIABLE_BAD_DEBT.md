# Exact variable-clock palindrome debts

The adjacent complete physical complement-state recurrence now has an exact original one-step palindrome criterion.

- `num_pal`: canonical endpoints and complemented body symmetry.
- `Fbody_pal_iff`: at a flat equal-endpoint return (terminal plus-one carry =1), the successor is palindromic iff every symmetric complementary raw coefficient is at least 9. The proof uses the exact carry period-two consequence of palindrome normalization, plus the effective initial and terminal carries1.
- `G11_pal_iff`: the only growing equal-endpoint case c=11 has palindrome iff the exact natural debt equation 11D+7=7B+2S holds.
- `bad_exact`: equivalence of those two exhaustive cases with the original next numeral being a palindrome, across every autonomous variable clock.
- `existence_of_avoid`: one finite physical complement state avoiding these debts on every actual iterate proves original DecimalLychrelExistence, using its first successor as seed.

Exact source 98a1dbb4a5e8ba430ddeb94e6130f589a5b2bec1; dependency adjacent VariableClockComplement d881c4abfd3ffc274702d77632780b0b9d35ebfe (whose exact closure is in VARIABLE_CLOCK.md). All five marked endpoints independently recompiled with Lean 4.19 warnings-as-errors and official lean4checker exit0, standard axioms only.

This criterion is complete but conditional: no all-time debt-avoiding invariant or finite seed has been established. Replay the adjacent exact source closure, then compile `VariableClockBadDebt.lean` with the same strict flags and official checker.
