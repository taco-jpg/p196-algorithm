import P196.Direct196Overflow.AZeroBinaryTailTwoColumn
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBinaryTailTwoColumn
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hu : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (_hf : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hp : FifteenFamily s) (_ha : a 10 = 0 ∨ a 10 = 11),
    a 10 = 11 :=
  @Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_first_output_eleven

example : ∀ (s t u : Nat → State) (a b : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hu : ∀ r, r < 10 → Transition (t r) (b r) (u r))
    (_hf : ∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1))
    (_hp : FifteenFamily s)
    (_ha : a 10 = 0 ∨ a 10 = 11) (_hb : b 10 = 0 ∨ b 10 = 11),
    a 10 = 11 ∧ b 10 = 0 :=
  @Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_two_column_outputs

example : ∀ (v : Fin 3),
    ∃ (s t u : Nat → State) (a b : Nat → Nat),
    FifteenFamily s ∧
    (s 0).low = (if v.val = 0 then 0 else 1) ∧
    (s 0).high = (if v.val = 2 then 1 else 0) ∧
    (s 0).delay.toNat = (if v.val = 1 then 4 else 5) ∧
    (∀ r, r < 10 → Transition (s r) (a r) (t r)) ∧
    (∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1)) ∧
    (∀ r, r < 10 → Transition (t r) (b r) (u r)) ∧
    (∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1)) ∧
    a 10 = 11 ∧ b 10 = 0 :=
  @Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_fixed_two_column_continuations

#print axioms Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_first_output_eleven
#print axioms Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_two_column_outputs
#print axioms Direct196Overflow.AZeroBinaryTailTwoColumn.fifteen_fixed_two_column_continuations
