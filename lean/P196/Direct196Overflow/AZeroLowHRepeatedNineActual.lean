import P196.Direct196Overflow.AZeroLowHRepeatedNine
import P196.Direct196Overflow.AZeroActualDualTrap

/-!
A physical consumer of the three-column disjunction.
The existing high-trap impossibility is used only with its full same-map
and remaining half-width guards, at the actual column j+2.
-/
namespace Direct196Overflow.AZeroLowHRepeatedNineActual
open FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFullColumns
open Direct196Overflow.AZeroLowHRepeatedNine
set_option autoImplicit false
set_option Elab.async false

theorem physical_three_columns_force_repeated_nine
    (W : Nat → Nat) (q : Nat → Nat → Nat) (j : Nat)
    (ha : ∀ r, r < 11 → Admissible (W r) (q r))
    (hcols : ∀ r, r < 10 → ∀ i, i < W (r+1) →
      q (r+1) i = nextColumns (q r) (W r) i)
    (hfit : ∀ r, 5 ≤ r → r < 11 → j+2 < W r)
    (hwidth : W 6 ≤ W 7)
    (hremain : 2*(j+2) ≤ W 6)
    (hf : LowHSuffix (fun r => actualState (W (r+5)) (q (r+5)) j))
    (hb : ∀ c, c < 3 → q 10 (j+c) = 0 ∨ q 10 (j+c) = 11) :
    q 7 j = 9 ∧ q 7 (j+1) = 9 := by
  let s : Nat → Nat → State :=
    fun c r => actualState (W (r+5)) (q (r+5)) (j+c)
  let a : Nat → Nat → Nat := fun c r => q (r+5) (j+c)
  have ht : ∀ c, c < 3 → ∀ r, r < 5 →
      Transition (s c r) (a c r) (s (c+1) r) := by
    intro c hc r hr
    have hi : j+c < W (r+5) := by
      have hw := hfit (r+5) (by omega) (by omega)
      omega
    simpa only [s,a,Nat.add_assoc] using
      actual_transition_full (W (r+5)) (q (r+5))
        (ha (r+5) (by omega)) (j+c) hi
  have he : ∀ c, c < 3 → ∀ r, r < 5 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1) := by
    intro c hc r hr
    have hi : j+c < W (r+5) := by
      have hw := hfit (r+5) (by omega) (by omega)
      omega
    have hinext : j+c < W ((r+5)+1) := by
      have hw := hfit ((r+5)+1) (by omega) (by omega)
      omega
    simpa only [s,a,Nat.add_assoc,Nat.reduceAdd] using
      (actual_emit_full (W (r+5)) (q (r+5))
        (ha (r+5) (by omega)) (j+c) hi).trans
          (hcols (r+5) (by omega) (j+c) hinext).symm
  have hfamily : LowHSuffix (s 0) := by
    simpa only [s,Nat.add_zero] using hf
  have hbinary : ∀ c, c < 3 → a c 5 = 0 ∨ a c 5 = 11 := by
    intro c hc
    exact hb c hc
  rcases three_columns_trap_or_repeated_nine s a ht he hfamily hbinary
    with htrap | hnine
  · exact False.elim
      (Direct196Overflow.AZeroActualDualTrap.physical_successor_avoids_high_trap
        (q 6) (q 7) (W 6) (W 7) (j+2)
        (ha 6 (by decide)) (ha 7 (by decide)) hwidth hremain
        (by intro i hi; exact (hcols 6 (by decide) i (by change i < W 7; exact Nat.lt_of_lt_of_le hi hwidth)).symm) htrap)
  · simpa only [a,Nat.reduceAdd,Nat.add_zero] using hnine

#print axioms physical_three_columns_force_repeated_nine
end Direct196Overflow.AZeroLowHRepeatedNineActual
