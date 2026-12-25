import P196.Direct196Overflow.AZeroLowGUpperSevenActual

open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroLowGUpperSeven
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+1 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : NineSurvivor (fun r => actualState (W r) (q r) j))
    (_hr : RootCoupled (fun r => actualState (W r) (q r) j))
    (_hH : (actualState (W 6) (q 6) j).high = 1)
    (_hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (_hwidth : W 1 ≤ W 2) (_hroom : 2*(j+2) ≤ W 1),
    q 1 (j+1) = 9 ∧ q 2 (j+1) = 6 ∧ q 7 (j+1) = 9 ∧
      q 10 (j+1) = 0 ∧
      SevenSurvivor (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroLowGUpperSevenActual.physical_nine_survivor_high_two_columns

#print axioms Direct196Overflow.AZeroLowGUpperSevenActual.physical_nine_survivor_high_two_columns
