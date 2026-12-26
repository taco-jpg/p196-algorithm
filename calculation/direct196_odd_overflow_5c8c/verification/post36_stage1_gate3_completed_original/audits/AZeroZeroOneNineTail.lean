import P196.Direct196Overflow.AZeroZeroOneNineTail

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineTail
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : ZeroOneTail s) (_hb : a 3 = 0 ∨ a 3 = 11), (a 0 = 9 ∧ a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0) ∨
    (a 0 = 14 ∧ a 1 = 9 ∧ a 2 = 0 ∧ a 3 = 0) ∨
    (a 0 = 17 ∧ a 1 = 14 ∧ a 2 = 5 ∧ a 3 = 11) :=
  @Direct196Overflow.AZeroZeroOneNineTail.zero_one_binary_tail_cases

#print axioms Direct196Overflow.AZeroZeroOneNineTail.zero_one_binary_tail_cases

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : ZeroOneTail s) (_hn : a 0 = 9)
    (_hb : a 3 = 0 ∨ a 3 = 11), ZeroOneTail t :=
  @Direct196Overflow.AZeroZeroOneNineTail.nine_tail_preserves_zero_one_ports

#print axioms Direct196Overflow.AZeroZeroOneNineTail.nine_tail_preserves_zero_one_ports

