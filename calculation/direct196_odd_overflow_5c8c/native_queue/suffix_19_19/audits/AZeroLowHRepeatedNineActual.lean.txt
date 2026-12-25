import P196.Direct196Overflow.AZeroLowHRepeatedNineActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHRepeatedNine
open Direct196Overflow.AZeroLowHRepeatedNineActual
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 5 ≤ r → r < 11 → j+2 < W r)
    (_hwidth : W 6 ≤ W 7)
    (_hremain : 2*(j+2) ≤ W 6)
    (_hf : LowHSuffix (fun r => actualState (W (r+5)) (q (r+5)) j))
    (_hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11),
    q 7 j = 9 ∧ q 7 (j+1) = 9 :=
  @Direct196Overflow.AZeroLowHRepeatedNineActual.physical_three_columns_force_repeated_nine

#print axioms Direct196Overflow.AZeroLowHRepeatedNineActual.physical_three_columns_force_repeated_nine
