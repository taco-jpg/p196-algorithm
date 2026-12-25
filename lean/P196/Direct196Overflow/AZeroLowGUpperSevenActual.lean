import P196.Direct196Overflow.AZeroLowGUpperSeven
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
The two-column coupled continuation on the same eleven admissible rows.
The P/L low-trap alternative is removed only with its explicit physical
width and half-cut guards at j+2. The remaining profile is not excluded.
-/
namespace Direct196Overflow.AZeroLowGUpperSevenActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroLowGUpperSeven
set_option autoImplicit false
set_option Elab.async false

theorem physical_nine_survivor_high_two_columns
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+1 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : NineSurvivor (fun r => actualState (W r) (q r) j))
    (hr : RootCoupled (fun r => actualState (W r) (q r) j))
    (hH : (actualState (W 6) (q 6) j).high = 1)
    (hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (hwidth : W 1 ≤ W 2) (hroom : 2*(j+2) ≤ W 1) :
    q 1 (j+1) = 9 ∧ q 2 (j+1) = 6 ∧ q 7 (j+1) = 9 ∧
      q 10 (j+1) = 0 ∧
      SevenSurvivor (fun r => actualState (W r) (q r) (j+2)) := by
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
  obtain ⟨v1,v2,v7,v10,hcases⟩ :=
    nine_survivor_high_two_columns_cases s a ht he hp hr hH hb
  refine ⟨v1,v2,v7,v10,?_⟩
  rcases hcases with htrap | hsurvive
  · exact False.elim
      (AZeroActualDualTrap.physical_successor_avoids_low_trap
        (q 1) (q 2) (W 1) (W 2) (j+2)
        (ha 1 (by decide)) (ha 2 (by decide)) hwidth hroom
        (fun x hx => hm 1 (by decide) x hx) htrap)
  · exact hsurvive

#print axioms physical_nine_survivor_high_two_columns
end Direct196Overflow.AZeroLowGUpperSevenActual
