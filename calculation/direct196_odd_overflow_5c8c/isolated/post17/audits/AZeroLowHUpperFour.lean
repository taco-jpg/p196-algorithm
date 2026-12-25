import P196.Direct196Overflow.AZeroLowHUpperFour
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHDoubleNine
open Direct196Overflow.AZeroLowHUpperFour
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : UpperOne (fun r => s (r+1)))
    (_hg : a 7 = 4) (_hb : a 10 = 0 ∨ a 10 = 11), FourResetCases s t a :=
  @Direct196Overflow.AZeroLowHUpperFour.upper_one_four_reset_cases

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_htn : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r))
    (_hen : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1))
    (_hp : UpperOne (fun r => s (r+1)))
    (_hg : a 7 = 4)
    (_hb : a 10 = 0 ∨ a 10 = 11)
    (_hbn : b 10 = 0 ∨ b 10 = 11), a 1 = 6+9*(s 1).high ∧ a 2 = 15 ∧ a 3 = 12 ∧ a 4 = 4 ∧
    a 5 = 9 ∧ a 6 = 9 ∧ a 7 = 4 ∧ a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0 ∧
    HighIReset t :=
  @Direct196Overflow.AZeroLowHUpperFour.upper_one_four_continuation

#print axioms Direct196Overflow.AZeroLowHUpperFour.upper_one_four_reset_cases
#print axioms Direct196Overflow.AZeroLowHUpperFour.upper_one_four_continuation
