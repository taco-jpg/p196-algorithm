import P196.Direct196Overflow.AZeroSevenRetainedContinuation
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighIResetSevenContinuation
open Direct196Overflow.AZeroSevenRetainedContinuation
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
    (_hp : SevenRetained s)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11),
    a 1 = 6+9*(s 1).high ∧ a 2 = 13 ∧ a 3 = 8 ∧ a 4 = 16 ∧
    a 5 = 14 ∧ a 6 = 9 ∧ a 7 = 0 ∧ a 8 = 0 ∧ a 9 = 5 ∧
    a 10 = 11 ∧ ZeroRetained t ∧ ZeroTailInputs b :=
  @Direct196Overflow.AZeroSevenRetainedContinuation.seven_retained_two_columns

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (_hp : SevenRetained (fun r => actualState (W r) (q r) j))
    (_hb : ∀ k, k < 2 → q 10 (j+k) = 0 ∨ q 10 (j+k) = 11),
    q 1 j = 6+9*(actualState (W 1) (q 1) j).high ∧
    q 2 j = 13 ∧ q 3 j = 8 ∧ q 4 j = 16 ∧ q 5 j = 14 ∧
    q 6 j = 9 ∧ q 7 j = 0 ∧ q 8 j = 0 ∧ q 9 j = 5 ∧ q 10 j = 11 ∧
    ZeroRetained (fun r => actualState (W r) (q r) (j+1)) ∧
    ZeroTailInputs (fun r => q r (j+1)) :=
  @Direct196Overflow.AZeroSevenRetainedContinuation.physical_seven_retained_two_columns

#print axioms Direct196Overflow.AZeroSevenRetainedContinuation.seven_retained_two_columns
#print axioms Direct196Overflow.AZeroSevenRetainedContinuation.physical_seven_retained_two_columns
