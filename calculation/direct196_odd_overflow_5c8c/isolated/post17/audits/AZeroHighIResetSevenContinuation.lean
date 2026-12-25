import P196.Direct196Overflow.AZeroHighIResetSevenContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperFour
open Direct196Overflow.AZeroHighIResetSevenContinuation
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t u v : Nat → State) (a b c : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_htm : ∀ r, 1 ≤ r → r < 10 → Transition (u r) (c r) (v r))
    (_hem : ∀ r, 1 ≤ r → r < 10 →
      emit (u r) (c r) (v r).high = c (r+1))
    (_hp : HighIReset s) (_hg : a 7 = 7)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11)
    (_hbm : c 10 = 0 ∨ c 10 = 11),
    b 1 = 7+9*(t 1).high ∧ b 2 = 13 ∧ b 3 = 8 ∧ b 4 = 16 ∧
    b 5 = 14 ∧ b 6 = 9 ∧ b 7 = 7 ∧ b 8 = 14 ∧ b 9 = 10 ∧
    b 10 = 0 ∧ SevenRetained u :=
  @Direct196Overflow.AZeroHighIResetSevenContinuation.high_I_reset_seven_three_column_continuation

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hg : q 7 j = 7)
    (_hb : ∀ k, k < 3 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11),
    q 1 (j+1) = 7+9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 13 ∧ q 3 (j+1) = 8 ∧ q 4 (j+1) = 16 ∧
    q 5 (j+1) = 14 ∧ q 6 (j+1) = 9 ∧ q 7 (j+1) = 7 ∧
    q 8 (j+1) = 14 ∧ q 9 (j+1) = 10 ∧ q 10 (j+1) = 0 ∧
    SevenRetained (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroHighIResetSevenContinuation.physical_high_I_reset_seven_continuation

#print axioms Direct196Overflow.AZeroHighIResetSevenContinuation.high_I_reset_seven_three_column_continuation
#print axioms Direct196Overflow.AZeroHighIResetSevenContinuation.physical_high_I_reset_seven_continuation
