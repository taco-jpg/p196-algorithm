import P196.Direct196Overflow.AZeroHighHFourColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroHighHFourColumn
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 4 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 4 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hf : HighHFamily (s 0))
    (_hbinary : ∀ c, c < 4 → a c 9 = 0 ∨ a c 9 = 11), False :=
  @Direct196Overflow.AZeroHighHFourColumn.high_H_four_columns_impossible

#print axioms Direct196Overflow.AZeroHighHFourColumn.high_H_four_columns_impossible
