import P196.Direct196Overflow.AZeroLowGControlContinuationActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
set_option autoImplicit false
set_option Elab.async false

example : ∀
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (_ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (_hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (_hfit : ∀ r, r < 11 → j < W r)
    (_hp : EndPorts (fun r => actualState (W r) (q r) j))
    (_hb : q 10 j = 0 ∨ q 10 j = 11),
    (q 0 j = 1 ∧ q 1 j = 5 ∧ q 2 j = 14 ∧ q 3 j = 9 ∧
      q 4 j = 0 ∧ q 5 j = 2 ∧ q 6 j = 5 ∧ q 7 j = 9 ∧
      q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0) ∧
    ThirdPorts (fun r => actualState (W r) (q r) (j+1)) :=
  @Direct196Overflow.AZeroLowGControlContinuationActual.physical_control_endpoint_binary_column_forces

#print axioms Direct196Overflow.AZeroLowGControlContinuationActual.physical_control_endpoint_binary_column_forces
