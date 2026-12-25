import P196.Direct196Overflow.AZeroHighIResetNext
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperFour
open Direct196Overflow.AZeroHighIResetNext
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : HighIReset s) (_hbinary : a 10 = 0 ∨ a 10 = 11),
    HighIResetNext s t a :=
  @Direct196Overflow.AZeroHighIResetNext.high_I_reset_binary_next_cases

example :
    ∀ (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, 1 ≤ r → r < 11 → j < W r)
    (_hp : HighIReset (fun r => actualState (W r) (q r) j))
    (_hbinary : q 10 j = 0 ∨ q 10 j = 11),
    HighIResetNext
      (fun r => actualState (W r) (q r) j)
      (fun r => actualState (W r) (q r) (j+1))
      (fun r => q r j) :=
  @Direct196Overflow.AZeroHighIResetNext.physical_high_I_reset_binary_next_cases

#print axioms Direct196Overflow.AZeroHighIResetNext.high_I_reset_binary_next_cases
#print axioms Direct196Overflow.AZeroHighIResetNext.physical_high_I_reset_binary_next_cases
