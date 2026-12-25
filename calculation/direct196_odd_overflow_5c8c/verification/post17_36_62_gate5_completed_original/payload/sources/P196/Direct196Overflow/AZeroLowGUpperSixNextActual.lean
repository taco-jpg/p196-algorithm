import P196.Direct196Overflow.AZeroLowGUpperSixNext
import P196.Direct196Overflow.AZeroFullColumns

/-!
The same eleven admissible rows and all ten complete nextColumns maps
supply the two original columns. Only the first D coefficient is binary.
Both successor alternatives remain open; no new row is selected.
-/
namespace Direct196Overflow.AZeroLowGUpperSixNextActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGUpperSix
open Direct196Overflow.AZeroLowGUpperSixNext
set_option autoImplicit false
set_option Elab.async false

theorem physical_six_survivor_two_columns
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+1 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : SixSurvivor (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) :
    (actualState (W 6) (q 6) j).high = 1 ∧
      SixContinuation (fun r => q r j)
        (fun r => actualState (W r) (q r) (j+1)) := by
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
  exact six_survivor_two_columns_cases s a ht he hp hb

#print axioms physical_six_survivor_two_columns
end Direct196Overflow.AZeroLowGUpperSixNextActual
