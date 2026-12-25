import P196.Direct196Overflow.AZeroLowFBinaryTail
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowFBinaryTail
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 3 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 3 → emit (s r) (a r) (t r).high = a (r+1))
    (_hG : (s 0).overflow = 0 ∧ (s 0).low = 1 ∧ (s 0).high = 0)
    (_hF : (s 1).overflow = 1 ∧ (s 1).low = 0 ∧
      (s 1).delay.toNat = 5+(s 1).high)
    (_hE : (s 2).overflow = 0 ∧ (s 2).low = 1 ∧ (s 2).high = 0)
    (_hbinary : a 3 = 0 ∨ a 3 = 11), False :=
  @Direct196Overflow.AZeroLowFBinaryTail.low_F_binary_tail_impossible

#print axioms Direct196Overflow.AZeroLowFBinaryTail.low_F_binary_tail_impossible
