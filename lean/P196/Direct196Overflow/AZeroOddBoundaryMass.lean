import P196.Direct196Overflow.AZeroTailResidue
import P196.Direct196Overflow.ZeroGapA

/-!
A zero central pair at the next even-width A boundary fixes the entire
coefficient mass to66. The same canonical ordinary196 successor would
then be divisible3, contradicting its established residue invariant.
No carry/centre selection, time threshold, trajectory, or inverse search
is included in this helper.
-/
namespace Direct196Overflow.AZeroOddBoundaryMass

open Lychrel196 DecimalDigits DecimalMass FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

/-- The exact reflected complete row has half-mass33 and full mass66. -/
theorem zero_center_full_mass (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 12) q)
    (hp : wordPrefix q (m + 5) = ZeroGapA.target m 0)
    (hcenter : q (m + 5) = 0) :
    wordSum q (2 * m + 12) = 66 := by
  have h0 : q 0 = 11 := by
    simpa [ZeroGapA.target] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m 0) hp 0 (by omega)
  have h1 : q 1 = 0 := by
    simpa [ZeroGapA.target] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m 0) hp 1 (by omega)
  have h2 : q 2 = 11 := by
    simpa [ZeroGapA.target] using
      ZeroGapBWhole.prefix_value q (m + 5) (ZeroGapA.target m 0) hp 2 (by omega)
  have hz : ∀ i, i < m → q (i + 3) = 0 := by
    intro i hi
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapA.target m 0) hp (i + 3) (by omega)
    have he : (ZeroGapA.target m 0).getD (i + 3) 0 = 0 := by
      change (List.replicate m 0 ++ [11,0]).getD i 0 = 0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hi),
        List.getElem?_replicate_of_lt hi,Option.getD_some]
    exact hv.trans he
  have hlast : q (m + 3) = 11 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapA.target m 0) hp (m + 3) (by omega)
    have he : (ZeroGapA.target m 0).getD (m + 3) 0 = 11 := by
      change (List.replicate m 0 ++ [11,0]).getD m 0 = 11
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  have hfollow : q (m + 4) = 0 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapA.target m 0) hp (m + 4) (by omega)
    have he : (ZeroGapA.target m 0).getD (m + 4) 0 = 0 := by
      change (List.replicate m 0 ++ [11,0]).getD (m + 1) 0 = 0
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he
  have hzero : wordSum (fun i => q (3 + i)) m = 0 := by
    calc
      wordSum (fun i => q (3 + i)) m = wordSum (fun _ => 0) m := by
        apply wordSum_congr
        intro i hi
        simpa only [Nat.add_comm] using hz i hi
      _ = 0 := wordSum_zero m
  have hrest : wordSum (fun i => q (3 + i)) (m + 3) = 11 := by
    change ((wordSum (fun i => q (3 + i)) m + q (3 + m)) +
      q (3 + (m + 1))) + q (3 + (m + 2)) = 11
    rw [hzero,show 3 + m = m + 3 by omega,
      show 3 + (m + 1) = m + 4 by omega,
      show 3 + (m + 2) = m + 5 by omega,hlast,hfollow,hcenter]
  have hfirst : wordSum q 3 = 22 := by
    simp only [wordSum,h0,h1,h2]
  have hhalf : wordSum q (m + 6) = 33 := by
    have hs := DecimalUnboundedMass.wordSum_split q 3 (m + 3)
    rw [show 3 + (m + 3) = m + 6 by omega,hfirst,hrest] at hs
    exact hs
  have hr : wordSum (fun i => q (m + 6 + i)) (m + 6) =
      wordSum q (m + 6) := by
    calc
      wordSum (fun i => q (m + 6 + i)) (m + 6) =
          wordSum (reflected q (m + 6)) (m + 6) := by
        apply wordSum_congr
        intro i hi
        change q (m + 6 + i) = q (m + 6 - 1 - i)
        have hs := ha.2.2.2.1 (m + 6 + i) (by omega)
        exact hs.trans (congrArg q (by omega))
      _ = wordSum q (m + 6) := wordSum_reflected q (m + 6)
  have hs := DecimalUnboundedMass.wordSum_split q (m + 6) (m + 6)
  rw [show (m + 6) + (m + 6) = 2 * m + 12 by omega,hr,hhalf] at hs
  exact hs

/-- No lateness or palindrome assumption is needed: the exact next
ordinary196 integer already contradicts the existing mod3 invariant. -/
theorem actual_zero_center_boundary_impossible (t m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d (2 * m + 12))
    (hp : wordPrefix (columnSum d (2 * m + 12)) (m + 5) = ZeroGapA.target m 0)
    (hcenter : columnSum d (2 * m + 12) (m + 5) = 0) : False := by
  have ha := NormalizationBridge.canonical_admissible _ _ _ hcan
  have hm := zero_center_full_mass (columnSum d (2 * m + 12)) m ha hp hcenter
  have hv := AZeroTailResidue.value_mod3_eq_wordSum
    (columnSum d (2 * m + 12)) (2 * m + 12)
  rw [hm] at hv
  have hs := step_eq_word_value (orbit 196 t) d
    (columnSum d (2 * m + 12)) (2 * m + 12) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d (2 * m + 12)) (2 * m + 12) at hs
  have hz : orbit 196 (t + 1) % 3 = 0 := by
    rw [hs,hv]
  exact Agent423.TemporalResidues.orbit196_mod3_nonzero (t + 1) hz

#print axioms zero_center_full_mass
#print axioms actual_zero_center_boundary_impossible

end Direct196Overflow.AZeroOddBoundaryMass
