import P196.Direct196Overflow.AZeroElevenFourTailActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (w : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hj : ∀ r, r < 11 → j+2 < W r)
    (_hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (_hp : SixContinuation w (fun r => actualState (W r) (q r) j))
    (_h16 : q 7 j = 16)
    (_hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11),
    q 8 j = 14 ∧ q 9 j = 5 ∧ q 10 j = 11 ∧
    q 7 (j+1) = 16 ∧ q 8 (j+1) = 14 ∧
    q 9 (j+1) = 10 ∧ q 10 (j+1) = 0 :=
  @Direct196Overflow.AZeroElevenFourTailActual.physical_six_continuation_sixteen

#print axioms Direct196Overflow.AZeroElevenFourTailActual.physical_six_continuation_sixteen
