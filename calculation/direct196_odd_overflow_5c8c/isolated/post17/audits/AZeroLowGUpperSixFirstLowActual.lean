import P196.Direct196Overflow.AZeroLowGUpperSixFirstLowActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (v : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+1 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : SixContinuation v (fun r => actualState (W r) (q r) j))
    (_hv : v 1 = 8) (_hH : (actualState (W 6) (q 6) j).high = 0)
    (_hG : q 7 j = 14), False :=
  @Direct196Overflow.AZeroLowGUpperSixFirstLowActual.physical_first_arm_low_H_fourteen_impossible

#print axioms Direct196Overflow.AZeroLowGUpperSixFirstLowActual.physical_first_arm_low_H_fourteen_impossible
