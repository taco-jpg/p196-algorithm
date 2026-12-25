import P196.Direct196Overflow.AZeroLowGUpperSixNextActual

open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSix
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+1 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : SixSurvivor (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11),
    (actualState (W 6) (q 6) j).high = 1 ∧
      SixContinuation (fun r => q r j)
        (fun r => actualState (W r) (q r) (j+1)) :=
  @Direct196Overflow.AZeroLowGUpperSixNextActual.physical_six_survivor_two_columns

#print axioms Direct196Overflow.AZeroLowGUpperSixNextActual.physical_six_survivor_two_columns
