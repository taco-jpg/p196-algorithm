import P196.Direct196Overflow.AZeroLowGUpperSixFirstLow
import P196.Direct196Overflow.AZeroFullColumns

/-!
Both columns remain on the same eleven complete physical rows.
This excludes only the specified first-arm/H.high0/G14 subcase.
-/
namespace Direct196Overflow.AZeroLowGUpperSixFirstLowActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSixNext
open Direct196Overflow.AZeroLowGUpperSixFirstLow
set_option autoImplicit false
set_option Elab.async false

theorem physical_first_arm_low_H_fourteen_impossible
    (v : Nat → Nat) (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+1 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : SixContinuation v (fun r => actualState (W r) (q r) j))
    (hv : v 1 = 8) (hH : (actualState (W 6) (q 6) j).high = 0)
    (hG : q 7 j = 14) : False := by
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 2 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      AZeroFullColumns.actual_transition_full (W r) (q r)
        (ha r (by omega)) (j+c) (by omega)
  have he : ∀ c, c < 2 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      (AZeroFullColumns.actual_emit_full (W r) (q r)
        (ha r (by omega)) (j+c) (by omega)).trans
          (hm r hr (j+c) (by omega))
  exact first_arm_low_H_fourteen_impossible v
    (s 0) (s 1) (s 2) (a 0) (a 1)
    (ht 0 (by decide)) (he 0 (by decide))
    (ht 1 (by decide)) (he 1 (by decide)) hp hv hH hG

#print axioms physical_first_arm_low_H_fourteen_impossible
end Direct196Overflow.AZeroLowGUpperSixFirstLowActual
