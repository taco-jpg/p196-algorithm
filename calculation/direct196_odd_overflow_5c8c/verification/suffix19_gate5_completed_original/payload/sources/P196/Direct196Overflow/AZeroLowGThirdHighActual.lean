import P196.Direct196Overflow.AZeroLowGThirdHigh
import P196.Direct196Overflow.AZeroFullColumns

/-!
The exact ThirdPorts high-H obstruction on the same eleven complete rows.
All ten adjacent maps remain explicit, including the unused preceding R map.
The j+1 bounds supply both columns; no centre or canonical reselection is used.
-/
namespace Direct196Overflow.AZeroLowGThirdHighActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdHigh
set_option autoImplicit false
set_option Elab.async false

theorem physical_third_ports_high_H_two_columns_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 11 → j+1 < W r)
    (hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (hH : (actualState (W 6) (q 6) j).high = 1)
    (haBinary : q 10 j = 0 ∨ q 10 j = 11)
    (hbBinary : q 10 (j+1) = 0 ∨ q 10 (j+1) = 11) : False := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let u : Nat → State := fun r => actualState (W r) (q r) (j+2)
  let a : Nat → Nat := fun r => q r j
  let b : Nat → Nat := fun r => q r (j+1)
  have hzero : ∀ r, r < 11 → j < W r := by
    intro r hr
    have hw := hfit r hr
    omega
  have ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r) := by
    intro r _hrlo hr
    exact actual_transition_full (W r) (q r) (ha r (by omega))
      j (hzero r (by omega))
  have he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1) := by
    intro r _hrlo hr
    exact (actual_emit_full (W r) (q r) (ha r (by omega))
      j (hzero r (by omega))).trans
        (hcols r hr j (hzero (r+1) (by omega))).symm
  have ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r) := by
    intro r _hrlo hr
    simpa only [t,b,u,Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega))
        (j+1) (hfit r (by omega))
  have he' : ∀ r, 1 ≤ r → r < 10 →
      emit (t r) (b r) (u r).high = b (r+1) := by
    intro r _hrlo hr
    simpa only [t,b,u,Nat.add_assoc] using
      (actual_emit_full (W r) (q r) (ha r (by omega))
        (j+1) (hfit r (by omega))).trans
          (hcols r hr (j+1) (hfit (r+1) (by omega))).symm
  exact third_ports_high_H_two_columns_impossible s t u a b
    ht he ht' he' hp hH haBinary hbBinary

#print axioms physical_third_ports_high_H_two_columns_impossible
end Direct196Overflow.AZeroLowGThirdHighActual
