import P196.Direct196Overflow.AZeroLowGUpperSixActual

open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroLowGUpperSix
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+2 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : NineSurvivor (fun r => actualState (W r) (q r) j))
    (_hr : RootCoupled (fun r => actualState (W r) (q r) j))
    (_hH : (actualState (W 6) (q 6) j).high = 0)
    (_hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hwidth : W 6 ≤ W 7) (_hroom : 2*(j+2) ≤ W 6),
    q 1 (j+1) = 8 ∧ q 2 (j+1) = 14 ∧ q 7 (j+1) = 9 ∧
      q 10 (j+1) = 0 ∧
      SixSurvivor (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroLowGUpperSixActual.physical_nine_survivor_low_three_columns

#print axioms Direct196Overflow.AZeroLowGUpperSixActual.physical_nine_survivor_low_three_columns
