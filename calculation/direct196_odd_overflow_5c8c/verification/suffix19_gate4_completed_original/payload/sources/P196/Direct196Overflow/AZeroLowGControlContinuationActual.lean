import P196.Direct196Overflow.AZeroLowGControlContinuation
import P196.Direct196Overflow.AZeroFullColumns

/-!
The necessary control continuation on the same eleven complete rows.
No new canonical row is selected and all ten adjacent maps remain explicit.
-/
namespace Direct196Overflow.AZeroLowGControlContinuationActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGSuccessorControl
open Direct196Overflow.AZeroLowGControlContinuation
set_option autoImplicit false
set_option Elab.async false

theorem physical_control_endpoint_binary_column_forces
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 11 → j < W r)
    (hp : EndPorts (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) :
    (q 0 j = 1 ∧ q 1 j = 5 ∧ q 2 j = 14 ∧ q 3 j = 9 ∧
      q 4 j = 0 ∧ q 5 j = 2 ∧ q 6 j = 5 ∧ q 7 j = 9 ∧
      q 8 j = 9 ∧ q 9 j = 0 ∧ q 10 j = 0) ∧
    ThirdPorts (fun r => actualState (W r) (q r) (j+1)) := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let a : Nat → Nat := fun r => q r j
  have ht : ∀ r, r < 10 → Transition (s r) (a r) (t r) := by
    intro r hr
    exact actual_transition_full (W r) (q r) (ha r (by omega))
      j (hfit r (by omega))
  have he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    exact (actual_emit_full (W r) (q r) (ha r (by omega))
      j (hfit r (by omega))).trans
        (hcols r hr j (hfit (r+1) (by omega))).symm
  exact endpoint_binary_column_forces s t a ht he hp hb

#print axioms physical_control_endpoint_binary_column_forces
end Direct196Overflow.AZeroLowGControlContinuationActual
