import P196.Direct196Overflow.AZeroLowHDoubleNine

open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowHUpperNine
open Direct196Overflow.AZeroLowHDoubleNine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 2 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 2 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : FifthPorts (s 0))
    (_hg : ∀ c, c < 2 → a c 6 = 9)
    (_hb : ∀ c, c < 2 → a c 9 = 0 ∨ a c 9 = 11), (s 0 5).high = 1 ∧ (UpperNine (s 2) ∨ UpperOne (s 2)) :=
  @Direct196Overflow.AZeroLowHDoubleNine.fifth_two_nines_upper_cases

#print axioms Direct196Overflow.AZeroLowHDoubleNine.fifth_two_nines_upper_cases
