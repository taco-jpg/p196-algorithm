import P196.Direct196Overflow.AZeroLowGSmallDelay
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSmallDelay
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (_hu : ∀ r, r < 4 → Transition (t r) (b r) (u r))
    (_hf : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1))
    (_hp : LowGFamily s 0) (_hb : a 9 = 0 ∨ a 9 = 11), False :=
  @Direct196Overflow.AZeroLowGSmallDelay.low_H_two_columns_impossible

#print axioms Direct196Overflow.AZeroLowGSmallDelay.low_H_two_columns_impossible

example : ∃ (s t u : Nat → State) (a b : Nat → Nat),
      LowGFamily s 1 ∧
      (∀ r, r < 9 → Transition (s r) (a r) (t r)) ∧
      (∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1)) ∧
      (∀ r, r < 9 → Transition (t r) (b r) (u r)) ∧
      (∀ r, r < 9 → emit (t r) (b r) (u r).high = b (r+1)) ∧
      a 9 = 0 ∧ b 9 = 0 :=
  @Direct196Overflow.AZeroLowGSmallDelay.high_H_two_column_witness

#print axioms Direct196Overflow.AZeroLowGSmallDelay.high_H_two_column_witness

