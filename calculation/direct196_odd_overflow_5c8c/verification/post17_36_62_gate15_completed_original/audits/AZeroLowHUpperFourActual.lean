import P196.Direct196Overflow.AZeroLowHUpperFourActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHDoubleNine
open Direct196Overflow.AZeroLowHUpperFour
set_option autoImplicit false
set_option Elab.async false

example : ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hcols : ∀ r, r < 10 → ∀ x, x < W (r+1) →
      q (r+1) x = nextColumns (q r) (W r) x)
    (_hp : UpperOne (fun r => actualState (W (r+1)) (q (r+1)) j))
    (_hg : q 7 j = 4)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11), q 1 j = 6+9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = 15 ∧ q 3 j = 12 ∧ q 4 j = 4 ∧ q 5 j = 9 ∧ q 6 j = 9 ∧
    q 7 j = 4 ∧ q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0 ∧
    HighIReset (fun r => actualState (W r) (q r) (j+1)) :=
  @Direct196Overflow.AZeroLowHUpperFourActual.physical_upper_one_four_continuation

#print axioms Direct196Overflow.AZeroLowHUpperFourActual.physical_upper_one_four_continuation
