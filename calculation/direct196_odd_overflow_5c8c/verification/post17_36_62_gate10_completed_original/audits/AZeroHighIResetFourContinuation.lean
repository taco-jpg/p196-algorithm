import P196.Direct196Overflow.AZeroHighIResetFourContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperFour
open Direct196Overflow.AZeroHighIResetFourContinuation
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : HighIReset s) (_hg : a 7 = 4)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    b 1 = 3+(t 6).high+9*(t 1).high ∧
    b 2 = 9+(t 6).high ∧ b 3 = (t 6).high ∧
    b 4 = 3*(t 6).high ∧ b 5 = 2+5*(t 6).high ∧
    b 6 = 5+9*(t 6).high ∧ b 7 = 9 ∧ b 8 = 9 ∧
    b 9 = 0 ∧ b 10 = 0 ∧ FourFollower u (t 6).high :=
  @Direct196Overflow.AZeroHighIResetFourContinuation.high_I_reset_four_two_column_continuation

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hg : q 7 j = 4)
    (_hb : q 10 j = 0 ∨ q 10 j = 11)
    (_hbn : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11),
    q 1 (j+1) = 3+(actualState (W 6) (q 6) (j+1)).high+
      9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 9+(actualState (W 6) (q 6) (j+1)).high ∧
    q 3 (j+1) = (actualState (W 6) (q 6) (j+1)).high ∧
    q 4 (j+1) = 3*(actualState (W 6) (q 6) (j+1)).high ∧
    q 5 (j+1) = 2+5*(actualState (W 6) (q 6) (j+1)).high ∧
    q 6 (j+1) = 5+9*(actualState (W 6) (q 6) (j+1)).high ∧
    q 7 (j+1) = 9 ∧ q 8 (j+1) = 9 ∧
    q 9 (j+1) = 0 ∧ q 10 (j+1) = 0 ∧
    FourFollower (fun r => actualState (W r) (q r) (j+2))
      (actualState (W 6) (q 6) (j+1)).high :=
  @Direct196Overflow.AZeroHighIResetFourContinuation.physical_high_I_reset_four_two_column_continuation

#print axioms Direct196Overflow.AZeroHighIResetFourContinuation.high_I_reset_four_two_column_continuation
#print axioms Direct196Overflow.AZeroHighIResetFourContinuation.physical_high_I_reset_four_two_column_continuation
