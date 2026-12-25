import P196.Direct196Overflow.AZeroLowGUpperSix
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
Three supplied columns on the same eleven admissible rows. The H/G
high-trap alternative is removed only with its explicit physical width
and half-cut guards at j+2. The L14/P8 profile remains unresolved.
-/
namespace Direct196Overflow.AZeroLowGUpperSixActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroLowGUpperSix
set_option autoImplicit false
set_option Elab.async false

theorem physical_nine_survivor_low_three_columns
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+2 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : NineSurvivor (fun r => actualState (W r) (q r) j))
    (hr : RootCoupled (fun r => actualState (W r) (q r) j))
    (hH : (actualState (W 6) (q 6) j).high = 0)
    (hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (hwidth : W 6 ≤ W 7) (hroom : 2*(j+2) ≤ W 6) :
    q 1 (j+1) = 8 ∧ q 2 (j+1) = 14 ∧ q 7 (j+1) = 9 ∧
      q 10 (j+1) = 0 ∧
      SixSurvivor (fun r => actualState (W r) (q r) (j+2)) := by
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      AZeroFullColumns.actual_transition_full (W r) (q r)
        (ha r (by omega)) (j+c) (by omega)
  have he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hfit := hj r (by omega)
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      (AZeroFullColumns.actual_emit_full (W r) (q r)
        (ha r (by omega)) (j+c) (by omega)).trans
          (hm r hr (j+c) (by omega))
  have hcases :=
    nine_survivor_low_three_columns_cases s a ht he hp hr hH hb
  rcases hcases with htrap | hsurvive
  · exact False.elim
      (AZeroActualDualTrap.physical_successor_avoids_high_trap
        (q 6) (q 7) (W 6) (W 7) (j+2)
        (ha 6 (by decide)) (ha 7 (by decide)) hwidth hroom
        (fun x hx => hm 6 (by decide) x hx) htrap)
  · exact hsurvive

#print axioms physical_nine_survivor_low_three_columns
end Direct196Overflow.AZeroLowGUpperSixActual
