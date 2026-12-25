import P196.Direct196Overflow.AZeroLowGUpperSix

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroLowGUpperSix
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : NineSurvivor (s 0)) (_hr : RootCoupled (s 0))
    (_hH : (s 0 6).high = 0)
    (_hb : ∀ c, c < 3 → a c 10 = 0 ∨ a c 10 = 11),
    HighTrapped (s 2 6) (s 2 7) ∨
      (a 1 1 = 8 ∧ a 1 2 = 14 ∧ a 1 7 = 9 ∧ a 1 10 = 0 ∧
        SixSurvivor (s 2)) :=
  @Direct196Overflow.AZeroLowGUpperSix.nine_survivor_low_three_columns_cases

#print axioms Direct196Overflow.AZeroLowGUpperSix.nine_survivor_low_three_columns_cases
