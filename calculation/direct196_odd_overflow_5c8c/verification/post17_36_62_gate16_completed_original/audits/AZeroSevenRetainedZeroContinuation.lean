import P196.Direct196Overflow.AZeroSevenRetainedZeroContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetSevenContinuation
open Direct196Overflow.AZeroSevenRetainedZeroContinuation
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
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11) (_hg0 : b 7 = 0),
    b 1 = 6+9*(t 1).high ∧ b 2 = 12 ∧ b 3 = 5 ∧ b 4 = 11 ∧
    b 5 = 4 ∧ b 6 = 9 ∧ b 7 = 0 ∧ b 8 = 0 ∧ b 9 = 0 ∧
    b 10 = 0 ∧ ZeroUpper u :=
  @Direct196Overflow.AZeroSevenRetainedZeroContinuation.seven_retained_zero_three_columns

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+2 < W r)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 2 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11)
    (_hg0 : q 7 (j+1) = 0),
    q 1 (j+1) = 6+9*(actualState (W 1) (q 1) (j+1)).high ∧
    q 2 (j+1) = 12 ∧ q 3 (j+1) = 5 ∧ q 4 (j+1) = 11 ∧
    q 5 (j+1) = 4 ∧ q 6 (j+1) = 9 ∧ q 7 (j+1) = 0 ∧
    q 8 (j+1) = 0 ∧ q 9 (j+1) = 0 ∧ q 10 (j+1) = 0 ∧
    ZeroUpper (fun r => actualState (W r) (q r) (j+2)) :=
  @Direct196Overflow.AZeroSevenRetainedZeroContinuation.physical_seven_retained_zero_three_columns

#print axioms Direct196Overflow.AZeroSevenRetainedZeroContinuation.seven_retained_zero_three_columns
#print axioms Direct196Overflow.AZeroSevenRetainedZeroContinuation.physical_seven_retained_zero_three_columns
