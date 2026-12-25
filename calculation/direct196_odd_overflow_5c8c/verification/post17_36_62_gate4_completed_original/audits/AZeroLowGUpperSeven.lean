import P196.Direct196Overflow.AZeroLowGUpperSeven

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroAbsorbingLow
open Direct196Overflow.AZeroLowGUpperSeven
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 2 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 2 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : NineSurvivor (s 0)) (_hr : RootCoupled (s 0))
    (_hH : (s 0 6).high = 1)
    (_hb : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11),
    a 1 1 = 9 ∧ a 1 2 = 6 ∧ a 1 7 = 9 ∧ a 1 10 = 0 ∧
      (LowTrapped (s 2 1) (s 2 2) ∨ SevenSurvivor (s 2)) :=
  @Direct196Overflow.AZeroLowGUpperSeven.nine_survivor_high_two_columns_cases

#print axioms Direct196Overflow.AZeroLowGUpperSeven.nine_survivor_high_two_columns_cases
