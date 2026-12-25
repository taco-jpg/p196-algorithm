import P196.Direct196Overflow.AZeroHighHFourColumn
import P196.Direct196Overflow.AZeroFullColumns

/-!
The four-column obstruction on the same ten complete rows P through D.
No R row or R carry premise is needed. Every adjacent full map is
retained, and every original column lies within its actual source width.
-/
namespace Direct196Overflow.AZeroHighHFourColumnActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroHighHFourColumn
set_option autoImplicit false
set_option Elab.async false

theorem physical_high_H_four_columns_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 10 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 9 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 10 → j+3 < W r)
    (hf : HighHFamily (fun r => actualState (W r) (q r) j))
    (hbinary : ∀ c, c < 4 → q 9 (j+c) = 0 ∨ q 9 (j+c) = 11) : False := by
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 4 → ∀ r, r < 9 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hi : j+c < W r := by
      have hw := hfit r (by omega)
      omega
    simpa only [s,a,Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega)) (j+c) hi
  have he : ∀ c, c < 4 → ∀ r, r < 9 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hi : j+c < W r := by
      have hw := hfit r (by omega)
      omega
    have hinext : j+c < W (r+1) := by
      have hw := hfit (r+1) (by omega)
      omega
    simpa only [s,a,Nat.add_assoc] using
      (actual_emit_full (W r) (q r) (ha r (by omega)) (j+c) hi).trans
        (hcols r hr (j+c) hinext).symm
  apply high_H_four_columns_impossible s a ht he
  · simpa only [s,Nat.add_zero] using hf
  · exact hbinary

#print axioms physical_high_H_four_columns_impossible
end Direct196Overflow.AZeroHighHFourColumnActual
