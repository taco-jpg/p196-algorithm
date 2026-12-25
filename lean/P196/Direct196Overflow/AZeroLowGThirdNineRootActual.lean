import P196.Direct196Overflow.AZeroLowGThirdNineRoot
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
The incoming R row and all ten complete successor maps remain on
the same eleven physical rows. The explicit H/G width and cut guards
remove only the trapped alternative; the remaining R/P balance choices
remain correlated with the same second target.
-/
namespace Direct196Overflow.AZeroLowGThirdNineRootActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
set_option autoImplicit false
set_option Elab.async false

theorem physical_third_ports_low_H_nine_root_survivor
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j+2 < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (hH : (actualState (W 6) (q 6) j).high = 0)
    (hG : q 7 j = 9)
    (hb : ∀ c, c < 2 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11)
    (hwidth : W 6 ≤ W 7) (hcut : 2*(j+2) ≤ W 6) :
    NineSurvivor (fun r => actualState (W r) (q r) (j+2)) ∧
      RootCoupled (fun r => actualState (W r) (q r) (j+2)) := by
  let s : Nat → Nat → State := fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hrow := hj r (by omega)
    have hi : j+c < W r := by omega
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      AZeroFullColumns.actual_transition_full (W r) (q r)
        (ha r (by omega)) (j+c) hi
  have he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hrow := hj r (by omega)
    have hi : j+c < W r := by omega
    have hnext : j+(c+1) = (j+c)+1 := by omega
    simpa only [s,a,hnext] using
      (AZeroFullColumns.actual_emit_full (W r) (q r)
        (ha r (by omega)) (j+c) hi).trans (hm r hr (j+c) hi)
  have result := third_ports_low_H_nine_root_cases s a ht he
    (by simpa only [s,Nat.add_zero] using hp)
    (by simpa only [s,Nat.add_zero] using hH)
    (by simpa only [a,Nat.add_zero] using hG)
    (by intro c hc; exact hb c hc)
  rcases result with htrap | hsurvive
  · exact False.elim (AZeroActualDualTrap.physical_successor_avoids_high_trap
      (q 6) (q 7) (W 6) (W 7) (j+2)
      (ha 6 (by decide)) (ha 7 (by decide)) hwidth hcut
      (hm 6 (by decide)) htrap)
  · exact hsurvive

#print axioms physical_third_ports_low_H_nine_root_survivor
end Direct196Overflow.AZeroLowGThirdNineRootActual

/- Additive one-column physical transport of the same coupled survivor. -/
namespace Direct196Overflow.AZeroLowGThirdNineRootActual
open Lychrel196 DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
set_option autoImplicit false
set_option Elab.async false

theorem physical_nine_survivor_root_synchronized_balances
    (q : Nat → Nat → Nat) (W : Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hj : ∀ r, r < 11 → j < W r)
    (hm : ∀ r, r < 10 → ∀ x, x < W r →
      nextColumns (q r) (W r) x = q (r+1) x)
    (hp : NineSurvivor (fun r => actualState (W r) (q r) j))
    (hr : RootCoupled (fun r => actualState (W r) (q r) j))
    (hb : q 10 j = 0 ∨ q 10 j = 11) :
    (actualState (W 1) (q 1) j).high =
        (actualState (W 1) (q 1) j).low ∧
    (actualState (W 1) (q 1) (j+1)).low =
        (actualState (W 1) (q 1) j).low ∧
    q 1 j = 6+(actualState (W 6) (q 6) j).high+
        9*(actualState (W 1) (q 1) j).low ∧
    SynchronizedUpper (6+(actualState (W 6) (q 6) j).high)
      (fun r => actualState (W r) (q r) (j+1)) ∧
    (actualState (W 6) (q 6) (j+1)).delay.toNat+
      (actualState (W 6) (q 6) (j+1)).low =
        4+(actualState (W 6) (q 6) (j+1)).high := by
  let s : Nat → State := fun r => actualState (W r) (q r) j
  let t : Nat → State := fun r => actualState (W r) (q r) (j+1)
  let a : Nat → Nat := fun r => q r j
  have ht : ∀ r, r < 10 → Transition (s r) (a r) (t r) := by
    intro r hrow
    exact AZeroFullColumns.actual_transition_full (W r) (q r)
      (ha r (by omega)) j (hj r (by omega))
  have he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hrow
    exact (AZeroFullColumns.actual_emit_full (W r) (q r)
      (ha r (by omega)) j (hj r (by omega))).trans
        (hm r hrow j (hj r (by omega)))
  exact nine_survivor_root_synchronized_balances s t a ht he hp hr hb

#print axioms physical_nine_survivor_root_synchronized_balances
end Direct196Overflow.AZeroLowGThirdNineRootActual
