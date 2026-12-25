import P196.Direct196Overflow.AZeroLowGControlContinuation
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : EndPorts s) (_hb : a 10 = 0 ∨ a 10 = 11),
    (a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 14 ∧ a 3 = 9 ∧
      a 4 = 0 ∧ a 5 = 2 ∧ a 6 = 5 ∧ a 7 = 9 ∧
      a 8 = 9 ∧ a 9 = 0 ∧ a 10 = 0) ∧ ThirdPorts t :=
  @Direct196Overflow.AZeroLowGControlContinuation.endpoint_binary_column_forces

#print axioms Direct196Overflow.AZeroLowGControlContinuation.endpoint_binary_column_forces
