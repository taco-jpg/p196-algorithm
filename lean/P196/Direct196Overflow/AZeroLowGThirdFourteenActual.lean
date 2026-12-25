import P196.Direct196Overflow.AZeroLowGThirdFourteen
import P196.Direct196Overflow.AZeroFullColumns

/-!
The conditional ThirdPorts low-H/G14 obstruction on the same eleven rows.
All ten complete adjacent maps remain explicit. The j+2 bounds supply
the three original columns; only the first two D entries must be binary.
-/
namespace Direct196Overflow.AZeroLowGThirdFourteenActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdFourteen
set_option autoImplicit false
set_option Elab.async false

theorem physical_third_ports_low_H_fourteen_three_columns_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, r < 11 → j+2 < W r)
    (hp : ThirdPorts (fun r => actualState (W r) (q r) j))
    (hH : (actualState (W 6) (q 6) j).high = 0)
    (hG : q 7 j = 14)
    (hbinary : ∀ c, c < 2 →
      q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) : False := by
  let s : Nat → Nat → State :=
    fun c r => actualState (W r) (q r) (j+c)
  let a : Nat → Nat → Nat := fun c r => q r (j+c)
  have hcfit : ∀ c, c < 3 → ∀ r, r < 11 → j+c < W r := by
    intro c hc r hr
    have hw := hfit r hr
    omega
  have ht : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r _hrlo hr
    simpa only [s,a,Nat.add_assoc] using
      actual_transition_full (W r) (q r) (ha r (by omega))
        (j+c) (hcfit c hc r (by omega))
  have he : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r _hrlo hr
    simpa only [s,a,Nat.add_assoc] using
      (actual_emit_full (W r) (q r) (ha r (by omega))
        (j+c) (hcfit c hc r (by omega))).trans
          (hcols r hr (j+c) (hcfit c hc (r+1) (by omega))).symm
  have hp' : ThirdPorts (s 0) := by
    simpa only [s,Nat.add_zero] using hp
  have hH' : (s 0 6).high = 0 := by
    simpa only [s,Nat.add_zero] using hH
  have hG' : a 0 7 = 14 := by
    simpa only [a,Nat.add_zero] using hG
  exact third_ports_low_H_fourteen_three_columns_impossible s a
    ht he hp' hH' hG' hbinary

#print axioms physical_third_ports_low_H_fourteen_three_columns_impossible
end Direct196Overflow.AZeroLowGThirdFourteenActual
