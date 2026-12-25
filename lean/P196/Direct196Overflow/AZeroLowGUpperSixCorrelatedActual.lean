import P196.Direct196Overflow.AZeroLowGUpperSixCorrelated
import P196.Direct196Overflow.AZeroFullColumns
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
The physical adapter keeps all eleven original rows, all ten complete maps,
and four available source columns. The explicit P/L width and cut guards
exclude only the shared low-trap alternative. The third G9 continuation remains.
-/
namespace Direct196Overflow.AZeroLowGUpperSixCorrelatedActual
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
open Direct196Overflow.AZeroLowGUpperSixCorrelated
set_option autoImplicit false
set_option Elab.async false

theorem physical_first_arm_low_H_four_columns
    (w : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+3 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : SixContinuation w (fun r => actualState (W r) (q r) j))
    (hw : w 1 = 8) (hH : (actualState (W 6) (q 6) j).high = 0)
    (hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (hwidth : W 1 ≤ W 2) (hcut : 2*(j+2) ≤ W 1) :
    q 7 j = 16 ∧ q 7 (j+1) = 16 ∧ q 7 (j+2) = 9 ∧
      q 1 (j+2) = 3 ∧ q 2 (j+2) = 13 ∧ q 3 (j+2) = 7 ∧
      q 4 (j+2) = 14 ∧ q 5 (j+2) = 9 ∧ q 6 (j+2) = 0 ∧
      q 8 (j+2) = 0 ∧ q 9 (j+2) = 5 ∧ q 10 (j+2) = 11 := by
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 4 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      AZeroFullColumns.actual_transition_full (W r) (q r) (ha r (by omega))
        (j+c) (by omega)
  have he : ∀ c, c < 4 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      (AZeroFullColumns.actual_emit_full (W r) (q r) (ha r (by omega))
        (j+c) (by omega)).trans (hm r hr (j+c) (by omega))
  have hx := first_arm_low_H_four_columns w
    (s 0) (s 1) (s 2) (s 3) (s 4) (a 0) (a 1) (a 2) (a 3)
    (ht 0 (by decide)) (he 0 (by decide))
    (ht 1 (by decide)) (he 1 (by decide))
    (ht 2 (by decide)) (he 2 (by decide))
    (ht 3 (by decide)) (he 3 (by decide))
    hp hw hH (hb 0 (by decide)) (hb 1 (by decide)) (hb 2 (by decide))
  rcases hx with trap | exact_column
  · exact False.elim
      ((AZeroActualDualTrap.physical_successor_avoids_low_trap
        (q 1) (q 2) (W 1) (W 2) (j+2) (ha 1 (by decide)) (ha 2 (by decide))
        hwidth hcut (hm 1 (by decide))) trap)
  · simpa only [s,a,Nat.add_zero,Nat.reduceAdd] using exact_column

#print axioms physical_first_arm_low_H_four_columns
end Direct196Overflow.AZeroLowGUpperSixCorrelatedActual
