import P196.Direct196Overflow.AZeroLowGSuccessorControl
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSmallDelay
open Direct196Overflow.AZeroLowGSuccessorControl
set_option autoImplicit false
set_option Elab.async false

example : ∃ (s t u : Nat → State) (a b : Nat → Nat),
      ((s 0).overflow = 1 ∧ (s 0).low = 0 ∧
        (s 0).high = 0 ∧ (s 0).delay.toNat = 3) ∧
      LowGFamily (fun r => s (r+1)) 1 ∧ EndPorts u ∧
      (∀ r, r < 10 → Transition (s r) (a r) (t r)) ∧
      (∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1)) ∧
      (∀ r, r < 10 → Transition (t r) (b r) (u r)) ∧
      (∀ r, r < 10 → emit (t r) (b r) (u r).high = b (r+1)) ∧
      (t 1).high = 0 ∧ b 1 = 9 ∧ a 5 = 9 ∧ a 7 = 4 ∧
      a 10 = 0 ∧ b 10 = 0 :=
  @large_second_P_low_high_witness

#print axioms Direct196Overflow.AZeroLowGSuccessorControl.large_second_P_low_high_witness
