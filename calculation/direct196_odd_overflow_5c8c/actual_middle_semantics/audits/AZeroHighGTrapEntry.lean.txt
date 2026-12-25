import P196.Direct196Overflow.AZeroHighGTrapEntry
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 4 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 4 → emit (s r) (a r) (t r).high = a (r+1))
    (_hH : (s 0).overflow = 1 ∧ (s 0).low = 0 ∧
      (s 0).delay.toNat = 2+(s 0).high)
    (_hG : (s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high = 1)
    (_hF : (s 2).overflow = 1 ∧ (s 2).low = 1 ∧
      (s 2).delay.toNat = 4+(s 2).high)
    (_hE : (s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1)
    (_hb : a 4 = 0 ∨ a 4 = 11),
HighTrapped (t 0) (t 1) :=
  @Direct196Overflow.AZeroHighGTrapEntry.delay_two_column_forces_high_trap

#print axioms Direct196Overflow.AZeroHighGTrapEntry.delay_two_column_forces_high_trap
