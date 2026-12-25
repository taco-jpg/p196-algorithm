import P196.Direct196Overflow.AZeroLowGUpperSixNext

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSix
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 2 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 2 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : SixSurvivor (s 0)) (_hb : a 0 10 = 0 ∨ a 0 10 = 11),
    (s 0 6).high = 1 ∧ SixContinuation (a 0) (s 1) :=
  @Direct196Overflow.AZeroLowGUpperSixNext.six_survivor_two_columns_cases

#print axioms Direct196Overflow.AZeroLowGUpperSixNext.six_survivor_two_columns_cases
