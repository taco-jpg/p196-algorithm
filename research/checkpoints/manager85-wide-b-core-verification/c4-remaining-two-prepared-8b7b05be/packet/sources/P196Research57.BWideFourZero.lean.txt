import P196.ExactModulo99Periods.Main
import P196.X07WideBMiddleFourActual
import P196Research70.BWideCFourResidue

/-! Source-only actual-196 c=4 necessity. All original first-hit data,
including the supplied predecessor, are retained. This excludes the
nonzero middle alternative, not the complete wide-B branch. -/
namespace P196Research57.BWideFourZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

private theorem actual_mod9_ne_three (t : Nat) :
    orbit 196 t % 9 ≠ 3 := by
  rw [Agent7.ResiduePeriods.orbit_mod9_pow]
  have hp := ExactLengthResidues.pow_mod_reduce_period 2 9 6 t (by decide)
  rw [Nat.mul_mod, hp]
  have ht : t % 6 < 6 := Nat.mod_lt t (by decide)
  have hc : t % 6 = 0 ∨ t % 6 = 1 ∨ t % 6 = 2 ∨
      t % 6 = 3 ∨ t % 6 = 4 ∨ t % 6 = 5 := by omega
  rcases hc with h | h | h | h | h | h <;> rw [h] <;> decide

private theorem actual_mod9_eight_time (t : Nat)
    (h : orbit 196 t % 9 = 8) : t % 6 = 5 := by
  rw [Agent7.ResiduePeriods.orbit_mod9_pow] at h
  have hp := ExactLengthResidues.pow_mod_reduce_period 2 9 6 t (by decide)
  rw [Nat.mul_mod, hp] at h
  have ht : t % 6 < 6 := Nat.mod_lt t (by decide)
  have hf : ∀ r : Fin 5, ((2 ^ (r : Nat) % 9) * (196 % 9)) % 9 ≠ 8 := by
    decide
  apply Classical.byContradiction
  intro hn
  have hr : t % 6 < 5 := by omega
  exact hf ⟨t % 6, hr⟩ h

private theorem middle_zero_digits (L m : Nat) (e : Nat → Nat)
    (hz : wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0]) :
    ∀ i, i < 4 → e (m+4+i) = 0 := by
  intro i hi
  have heq := ZeroGapBWhole.prefix_value
    (fun j => columnSum e L (m+4+j)) 4 [0,0,0,0] hz i hi
  have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hp : columnSum e L (m+4+i) = 0 := by
    rcases hc with rfl | rfl | rfl | rfl <;> exact heq
  change e (m+4+i) + e (L-1-(m+4+i)) = 0 at hp
  omega

/-- The original four middle columns and digits of the supplied predecessor
are zero under the actual first-hit wide-B hypotheses at c=4. -/
theorem actual_four_middle_zero
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hml : m+4 ≤ L) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hezero : carry (columnSum e L) L = 0)
    (heprefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      ∀ i, i < 4 → e (m+4+i) = 0 := by
  have hc := X07WideBMiddleFourActual.actual_four_middle_word_cases
    t L m d e ht hm hml hwide hcan hgrowth hfirst hpal hp he hezero heprefix hL
  rcases hc with hz | hn
  · exact ⟨hz, middle_zero_digits L m e hz⟩
  · have h0 := ZeroGapBWhole.prefix_value
      (fun i => columnSum e L (m+4+i)) 4 [5,15,15,5] hn 0 (by decide)
    have h1 := ZeroGapBWhole.prefix_value
      (fun i => columnSum e L (m+4+i)) 4 [5,15,15,5] hn 1 (by decide)
    change columnSum e L (m+4+0) = 5 at h0
    change columnSum e L (m+4+1) = 15 at h1
    rw [Nat.add_zero] at h0
    have hv := P196Research70.BWideCFourResidue.actual196_cfour_nonzero_middle_mod_nine
      t L m e (by omega) hL he heprefix h0 h1
    exact False.elim (actual_mod9_ne_three t hv)

/-- The same original first-hit tuple retains all four zero predecessor
columns and digits, has actual successor residue8, and lies in phase5.
The global frontier bound110 sharpens to113 without an extra premise. -/
theorem actual_four_middle_zero_phase
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hml : m+4 ≤ L) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (he : Canonical (orbit 196 (t-1)) e L)
    (hezero : carry (columnSum e L) L = 0)
    (heprefix : wordPrefix (columnSum e L) (m+4) = ZeroGapB.source m)
    (hL : L = 2*(m+4)+4) :
    wordPrefix (fun i => columnSum e L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → e (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t := by
  have hz := actual_four_middle_zero
    t L m d e ht hm hml hwide hcan hgrowth hfirst hpal hp he hezero heprefix hL
  have h0 := ZeroGapBWhole.prefix_value
    (fun i => columnSum e L (m+4+i)) 4 [0,0,0,0] hz.1 0 (by decide)
  have h1 := ZeroGapBWhole.prefix_value
    (fun i => columnSum e L (m+4+i)) 4 [0,0,0,0] hz.1 1 (by decide)
  change columnSum e L (m+4+0) = 0 at h0
  change columnSum e L (m+4+1) = 0 at h1
  rw [Nat.add_zero] at h0
  have hv := P196Research70.BWideCFourResidue.actual196_cfour_zero_middle_mod_nine
    t L m e (by omega) hL he heprefix h0 h1
  have hphase := actual_mod9_eight_time t hv
  exact ⟨hz.1, hz.2, hv, hphase, by omega⟩

#print axioms actual_four_middle_zero
#print axioms actual_four_middle_zero_phase

end P196Research57.BWideFourZero
