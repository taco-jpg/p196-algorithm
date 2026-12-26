import P196.Direct196Overflow.AZeroElevenFourLowETail
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 7 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 7 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_g : (s 7).overflow = 0 ∧ (s 7).low = 1 ∧ (s 7).high = 1)
    (_f : (s 8).overflow = 1 ∧ (s 8).low = 1 ∧
      (s 8).delay.toNat = 4+(s 8).high)
    (_e : (s 9).overflow = 0 ∧ (s 9).low = 1 ∧ (s 9).high = 0)
    (_hb : a 10 = 0 ∨ a 10 = 11),
    a 9 = 5 ∧ a 10 = 11 ∧
    ((a 7 = 9 ∧ a 8 = 0 ∧ (s 8).high = 0) ∨
     (a 7 = 14 ∧ a 8 = 9 ∧ (s 8).high = 1)) :=
  @Direct196Overflow.AZeroElevenFourLowETail.eleven_four_low_E_binary_inputs
#print axioms Direct196Overflow.AZeroElevenFourLowETail.eleven_four_low_E_binary_inputs
