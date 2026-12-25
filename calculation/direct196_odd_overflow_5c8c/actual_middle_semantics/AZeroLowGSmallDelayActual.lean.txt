import P196.Direct196Overflow.AZeroLowGSmallDelay
import P196.Direct196Overflow.AZeroFullColumns

/-!
The low-H two-column obstruction on the same eleven actual rows.
Rows0..10 are R,P,L,K,J,I,H,G,F,E,D; the local family starts at P.
All adjacent maps are retained. The second column only needs P/L/K/J.
-/
namespace Direct196Overflow.AZeroLowGSmallDelayActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowGSmallDelay
set_option autoImplicit false
set_option Elab.async false

theorem physical_low_H_two_columns_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r)
    (hp : LowGFamily (fun r => actualState (W (r+1)) (q (r+1)) j) 0)
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  let s : Nat → State := fun r => actualState (W (r+1)) (q (r+1)) j
  let t : Nat → State := fun r => actualState (W (r+1)) (q (r+1)) (j+1)
  let u : Nat → State := fun r => actualState (W (r+1)) (q (r+1)) ((j+1)+1)
  let a : Nat → Nat := fun r => q (r+1) j
  let b : Nat → Nat := fun r => q (r+1) (j+1)
  have ht : ∀ r, r < 9 → Transition (s r) (a r) (t r) := by
    intro r hr
    have hf := hfit (r+1) (by omega) (by omega)
    exact actual_transition_full (W (r+1)) (q (r+1)) (ha (r+1) (by omega))
      j (by omega)
  have he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1) := by
    intro r hr
    have hf := hfit (r+1) (by omega) (by omega)
    have hn := hfit ((r+1)+1) (by omega) (by omega)
    exact (actual_emit_full (W (r+1)) (q (r+1)) (ha (r+1) (by omega))
      j (by omega)).trans (hcols (r+1) (by omega) j (by omega)).symm
  have hu : ∀ r, r < 4 → Transition (t r) (b r) (u r) := by
    intro r hr
    exact actual_transition_full (W (r+1)) (q (r+1)) (ha (r+1) (by omega))
      (j+1) (hfit (r+1) (by omega) (by omega))
  have hf : ∀ r, r < 3 → emit (t r) (b r) (u r).high = b (r+1) := by
    intro r hr
    exact (actual_emit_full (W (r+1)) (q (r+1)) (ha (r+1) (by omega))
      (j+1) (hfit (r+1) (by omega) (by omega))).trans
        (hcols (r+1) (by omega) (j+1)
          (hfit ((r+1)+1) (by omega) (by omega))).symm
  exact low_H_two_columns_impossible s t u a b ht he hu hf hp hb

theorem physical_low_H_through_root_center_impossible
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hw : ∀ r, 1 ≤ r → r < 11 → W 0 < W r)
    (hj : j ≤ W 0 / 2)
    (hp : LowGFamily (fun r => actualState (W (r+1)) (q (r+1)) j) 0)
    (hb : q 10 j = 0 ∨ q 10 j = 11) : False := by
  have hpos : 0 < W 0 := (ha 0 (by decide)).1
  have hfit : ∀ r, 1 ≤ r → r < 11 → j+1 < W r := by
    intro r hr hr11
    have hwr := hw r hr hr11
    omega
  exact physical_low_H_two_columns_impossible W q j ha hcols hfit hp hb

#print axioms physical_low_H_two_columns_impossible
#print axioms physical_low_H_through_root_center_impossible
end Direct196Overflow.AZeroLowGSmallDelayActual
