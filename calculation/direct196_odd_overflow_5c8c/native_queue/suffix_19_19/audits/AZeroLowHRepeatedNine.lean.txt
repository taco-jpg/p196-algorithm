import P196.Direct196Overflow.AZeroLowHRepeatedNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroLowHRepeatedNine
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 3 → ∀ r, r < 5 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 3 → ∀ r, r < 5 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hf : LowHSuffix (s 0))
    (_hb : ∀ c, c < 3 → a c 5 = 0 ∨ a c 5 = 11),
    HighTrapped (s 2 1) (s 2 2) ∨ (a 0 2 = 9 ∧ a 1 2 = 9) :=
  @Direct196Overflow.AZeroLowHRepeatedNine.three_columns_trap_or_repeated_nine

#print axioms Direct196Overflow.AZeroLowHRepeatedNine.three_columns_trap_or_repeated_nine
