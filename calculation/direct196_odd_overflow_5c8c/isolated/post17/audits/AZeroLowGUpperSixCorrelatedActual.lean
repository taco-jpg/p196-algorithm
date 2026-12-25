import P196.Direct196Overflow.AZeroLowGUpperSixCorrelatedActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (w : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+3 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : SixContinuation w (fun r => actualState (W r) (q r) j))
    (_hw : w 1 = 8) (_hH : (actualState (W 6) (q 6) j).high = 0)
    (_hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hwidth : W 1 ≤ W 2) (_hcut : 2*(j+2) ≤ W 1),
    q 7 j = 16 ∧ q 7 (j+1) = 16 ∧ q 7 (j+2) = 9 ∧
      q 1 (j+2) = 3 ∧ q 2 (j+2) = 13 ∧ q 3 (j+2) = 7 ∧
      q 4 (j+2) = 14 ∧ q 5 (j+2) = 9 ∧ q 6 (j+2) = 0 ∧
      q 8 (j+2) = 0 ∧ q 9 (j+2) = 5 ∧ q 10 (j+2) = 11 :=
  @Direct196Overflow.AZeroLowGUpperSixCorrelatedActual.physical_first_arm_low_H_four_columns

#print axioms Direct196Overflow.AZeroLowGUpperSixCorrelatedActual.physical_first_arm_low_H_four_columns
