import P196.Direct196Overflow.AZeroSavedExitTwoColumn
import P196.Direct196Overflow.AZeroFullColumns

/-!
Physical binding of the exact retained m6 exit obstruction.
Every state and coefficient comes from the same eleven complete rows q/W.
The second endpoint covers the root centre too: all later rows are longer
than the nonempty root, so the two needed ordinary columns remain valid.
-/
namespace Direct196Overflow.AZeroSavedExitActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroSavedExitTwoColumn
set_option autoImplicit false
set_option Elab.async false

/-- Bind both original columns to the same complete physical rows. -/
theorem physical_exit_two_columns_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (hp : ExitFamily (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let u : Nat → State := fun r => actualState (W r) (q r) ((j+1)+1)
  let a : Nat → Nat := fun r => q r j
  let b : Nat → Nat := fun r => q r (j+1)
  have ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r) := by
    intro r hr hr10
    have hf := hfit r hr (by omega)
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j (by omega)
  have he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr hr10
    have hf := hfit r hr (by omega)
    have hn := hfit (r+1) (by omega) (by omega)
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j (by omega)).trans
      (hcols r hr10 j (by omega)).symm
  have ht' : ∀ r, 1 ≤ r → r < 10 → Transition (t r) (b r) (u r) := by
    intro r hr hr10
    exact actual_transition_full (W r) (q r) (ha r (by omega)) (j+1)
      (hfit r hr (by omega))
  have he' : ∀ r, 1 ≤ r → r < 9 →
      emit (t r) (b r) (u r).high = b (r+1) := by
    intro r hr hr9
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) (j+1)
      (hfit r hr (by omega))).trans
        (hcols r (by omega) (j+1) (hfit (r+1) (by omega) (by omega))).symm
  exact exit_two_columns_impossible s t u a b ht he ht' he' hp hb

/-- The exact exit is impossible at any cut through the root centre.
All ten complete maps and all eleven actual widths are retained. No
terminal assumption, second binary output, or orbit membership is needed. -/
theorem physical_exit_through_root_center_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hw : ∀ r, 1 ≤ r → r < 11 → W 0 < W r)
    (hj : j ≤ W 0 / 2)
    (hp : ExitFamily (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  have hpos : 0 < W 0 := (ha 0 (by decide)).1
  have hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r := by
    intro r hr hr11
    have hwr := hw r hr hr11
    omega
  exact physical_exit_two_columns_impossible W q j ha hcols hfit hp hb

/-- Bind the independent P101/R-delay contradiction to one SAME complete
physical column. All eleven widths and all ten full maps are retained. -/
theorem physical_root_delay_one_column_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 11 → j < W r)
    (hr : DecimalDigits.carry (q 0) (W 0) = 1)
    (hd : 7 ≤ (actualState (W 0) (q 0) j).delay.toNat)
    (hp : Port (actualState (W 1) (q 1) j) 1 1 0 1)
    (hTail : TailFamily (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let a : Nat → Nat := fun r => q r j
  have ht : ∀ r, r < 10 → Transition (s r) (a r) (t r) := by
    intro r hr10
    exact actual_transition_full (W r) (q r) (ha r (by omega)) j
      (hfit r (by omega))
  have he : ∀ r, r < 10 →
      emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr10
    exact (actual_emit_full (W r) (q r) (ha r (by omega)) j
      (hfit r (by omega))).trans
        (hcols r hr10 j (hfit (r+1) (by omega))).symm
  exact root_delay_one_column_impossible s t a ht he hr hd hp hTail hb

#print axioms physical_exit_two_columns_impossible
#print axioms physical_exit_through_root_center_impossible
#print axioms physical_root_delay_one_column_impossible
end Direct196Overflow.AZeroSavedExitActual
