import P196.Direct196Overflow.AZeroTailWidth
import P196.Agent119EightFamilies.TemporalResidues

/-!
The minimum-width [5,5] survivor is incompatible with the actual196 residue
invariant. The SAME source prefix and its admissible reflection determine
half-mass33 and full coefficient mass66. The actual next integer therefore
has residue0 modulo3. No new trajectory or inverse enumeration is used.
-/
namespace Direct196Overflow.AZeroTailResidue

open Lychrel196 DecimalDigits DecimalMass FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

private theorem tail55_half_mass (q : Nat → Nat) (m : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,5]) :
    wordSum q (m + 4) = 33 := by
  have h0 : q 0 = 14 := by
    simpa [ZeroGapASecond.join] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapASecond.join [14,14,0] m 0 [5,5]) hp 0 (by omega)
  have h1 : q 1 = 14 := by
    simpa [ZeroGapASecond.join] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapASecond.join [14,14,0] m 0 [5,5]) hp 1 (by omega)
  have h2 : q 2 = 0 := by
    simpa [ZeroGapASecond.join] using
      ZeroGapBWhole.prefix_value q (m + 5)
        (ZeroGapASecond.join [14,14,0] m 0 [5,5]) hp 2 (by omega)
  have hz : ∀ i, i < m → q (i + 3) = 0 := by
    intro i hi
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,5]) hp (i + 3) (by omega)
    have hg : (ZeroGapASecond.join [14,14,0] m 0 [5,5]).getD (i + 3) 0 = 0 := by
      change (List.replicate m 0 ++ [5,5]).getD i 0 = 0
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hi),
        List.getElem?_replicate_of_lt hi]
    exact hv.trans hg
  have hlast : q (m + 3) = 5 := by
    have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [5,5]) hp (m + 3) (by omega)
    have hg : (ZeroGapASecond.join [14,14,0] m 0 [5,5]).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,5]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp)]
      simp
    exact hv.trans hg
  have hzero : wordSum (fun i => q (3 + i)) m = 0 := by
    calc
      wordSum (fun i => q (3 + i)) m = wordSum (fun _ => 0) m := by
        apply wordSum_congr
        intro i hi
        simpa only [Nat.add_comm] using hz i hi
      _ = 0 := wordSum_zero m
  have hlastPart : wordSum (fun i => q (3 + i)) (m + 1) = 5 := by
    change wordSum (fun i => q (3 + i)) m + q (3 + m) = 5
    rw [hzero,show 3 + m = m + 3 by omega,hlast]
  have hfirstPart : wordSum q 3 = 28 := by
    simp only [wordSum,h0,h1,h2]
  have hs := DecimalUnboundedMass.wordSum_split q 3 (m + 1)
  rw [show 3 + (m + 1) = m + 4 by omega,hfirstPart,hlastPart] at hs
  exact hs

/-- Reflection completes the same minimum-width source to total mass66. -/
theorem tail55_full_mass (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 8) q)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,5]) :
    wordSum q (2 * m + 8) = 66 := by
  have hh := tail55_half_mass q m hp
  have hr : wordSum (fun i => q (m + 4 + i)) (m + 4) =
      wordSum q (m + 4) := by
    calc
      wordSum (fun i => q (m + 4 + i)) (m + 4) =
          wordSum (reflected q (m + 4)) (m + 4) := by
        apply wordSum_congr
        intro i hi
        change q (m + 4 + i) = q (m + 4 - 1 - i)
        have hs := ha.2.2.2.1 (m + 4 + i) (by omega)
        exact hs.trans (congrArg q (by omega))
      _ = wordSum q (m + 4) := wordSum_reflected q (m + 4)
  have hs := DecimalUnboundedMass.wordSum_split q (m + 4) (m + 4)
  rw [show (m + 4) + (m + 4) = 2 * m + 8 by omega,hr,hh] at hs
  exact hs

private theorem ten_power_mod3 (k : Nat) : 10 ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ,Nat.mul_mod,ih]

private theorem value_mod3_mass (q : Nat → Nat) (L : Nat) :
    value q L % 3 = wordSum q L % 3 := by
  induction L with
  | zero => rfl
  | succ L ih =>
      change (value q L + q L * 10 ^ L) % 3 = (wordSum q L + q L) % 3
      simp only [Nat.add_mod,Nat.mul_mod,ten_power_mod3,ih,
        Nat.mul_one,Nat.mod_mod]

/-- The next integer would be divisible3, contradicting the established
actual196 invariant. The canonical source and its complete width are fixed. -/
theorem actual_tail55_boundary_impossible (t m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d (2 * m + 8))
    (hp : wordPrefix (columnSum d (2 * m + 8)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [5,5]) : False := by
  have ha := NormalizationBridge.canonical_admissible _ _ _ hcan
  have hm := tail55_full_mass (columnSum d (2 * m + 8)) m ha hp
  have hv := value_mod3_mass (columnSum d (2 * m + 8)) (2 * m + 8)
  rw [hm] at hv
  have hs := step_eq_word_value (orbit 196 t) d
    (columnSum d (2 * m + 8)) (2 * m + 8) hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d (2 * m + 8)) (2 * m + 8) at hs
  have hz : orbit 196 (t + 1) % 3 = 0 := by
    rw [hs,hv]
  exact Agent423.TemporalResidues.orbit196_mod3_nonzero (t + 1) hz

/-- All four original follower0 rows remain explicit. The [5,5] row now
has the same strict width bound as [14,5]; the separately owned [14,14]
guarded-even refinement is not assumed here. -/
theorem actual_zero_follower_widths (t L m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d (L - 1))
    (hbase : 2 * m + 9 ≤ L)
    (hp : wordPrefix (columnSum d (L - 1)) (m + 5) ∈
      ASecondZeroSurvivors.rowsZeroSurvivors m) :
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 11 ≤ L) ∨
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 10 ≤ L) ∨
    (wordPrefix (columnSum d (L - 1)) (m + 5) =
        ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 11 ≤ L) ∨
    wordPrefix (columnSum d (L - 1)) (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14] := by
  have ha := NormalizationBridge.canonical_admissible _ _ _ hcan
  rcases AZeroTailWidth.zero_follower_widths (columnSum d (L - 1)) L m ha hbase hp with
    h55 | h514 | h145 | h1414
  · rcases h55 with ⟨hrow,hsmall | hlarge⟩
    · have hK : L - 1 = 2 * m + 8 := by omega
      have hc : Canonical (orbit 196 t) d (2 * m + 8) := by
        simpa only [hK] using hcan
      have hrow' : wordPrefix (columnSum d (2 * m + 8)) (m + 5) =
          ZeroGapASecond.join [14,14,0] m 0 [5,5] := by
        simpa only [hK] using hrow
      exact False.elim (actual_tail55_boundary_impossible t m d hc hrow')
    · exact Or.inl ⟨hrow,hlarge⟩
  · exact Or.inr (Or.inl h514)
  · exact Or.inr (Or.inr (Or.inl h145))
  · exact Or.inr (Or.inr (Or.inr h1414))

#print axioms tail55_full_mass
#print axioms actual_tail55_boundary_impossible
#print axioms actual_zero_follower_widths

end Direct196Overflow.AZeroTailResidue
