import P196.Direct196Overflow.FirstHitZeroFrontier
import P196.Direct196Overflow.AZeroTailMod11
import P196.Direct196Overflow.AZeroTailBinaryCenter
import P196.Direct196Overflow.EvenPrefixWidth

/-!
Sharpen only the A widths in the existing first-hit zero frontier.
Both canonical predecessors are the witnesses already selected by that
frontier. The residue exclusions apply to the same time-(t-2) source;
the mixed tails retain the same actual outgoing coefficient, and the
all-even tail also uses its inherited first-hit nonpalindrome fact.
Every original follower, row-membership and width condition is retained.
The entire B clause is unchanged. No additional predecessor is selected.
-/
namespace Direct196Overflow.FirstHitSharpFrontier

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

/-- Bind the already selected canonical f and e directly. Only the
normalization witness is introduced, and canonical uniqueness identifies
its output with e at the same ordinary successor time. -/
private theorem selected_next_columns
    (t L : Nat) (e f : Nat → Nat) (ht : 2 ≤ t)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hf : Canonical (orbit 196 (t - 2)) f (L - 1)) :
    ∀ i, i < L →
      nextColumns (columnSum f (L - 1)) (L - 1) i = columnSum e L i := by
  obtain ⟨g,hg,hrep⟩ := FoldedDecimal.representation_next
    (orbit 196 (t - 2)) f (columnSum f (L - 1)) (L - 1)
      hf (fun _ _ => rfl)
  change Canonical (orbit 196 ((t - 2) + 1)) g
    (nextWidth (columnSum f (L - 1)) (L - 1)) at hg
  rw [show (t - 2) + 1 = t - 1 by omega] at hg
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg he
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

/-- The retained e has actual carry0, so its canonical normalized digits
are identified directly with the retained current d. -/
private theorem selected_current_columns
    (t L : Nat) (d e : Nat → Nat) (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d L)
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hce : DecimalDigits.carry (columnSum e L) L = 0) :
    ∀ i, i < L →
      nextColumns (columnSum e L) L i = columnSum d L i := by
  have hn := FoldedDecimal.canonical_next_no_overflow
    (orbit 196 (t - 1)) e L he hce
  change Canonical (orbit 196 ((t - 1) + 1))
    (output (columnSum e L)) L at hn
  rw [show (t - 1) + 1 = t by omega] at hn
  obtain ⟨_,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hn hcan
  intro i hi
  simp only [nextColumns,hce,if_true,columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

theorem actual_first_hit_overflow_sharp_frontier (t L : Nat) (d : Nat → Nat)
    (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (∃ m b, 4 ≤ m ∧ (b = 0 ∨ b = 11) ∧ m + 5 ≤ L ∧
      wordPrefix (columnSum d L) (m + 5) = ZeroGapA.target m b ∧
      ∃ e f : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        Canonical (orbit 196 (t - 2)) f (L - 1) ∧
        DecimalDigits.carry (columnSum f (L - 1)) (L - 1) = 1 ∧
        columnSum f (L - 1) 0 = 14 ∧
        ((b = 0 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 10 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsZeroSurvivors m ∧
            ((wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 12 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 13 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L) := by
  have hpalStep : Palindrome (step (value d L)) := by
    rw [hcan.2.2.2]
    exact hpal
  have hbinary : ∀ i, i < L →
      columnSum d L i = 0 ∨ columnSum d L i = 11 :=
    ((DecimalDigits.step_palindrome_iff_overflow d L hcan.1
      hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
  rcases FirstHitZeroFrontier.actual_first_hit_overflow_zero_frontier
      t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    refine Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,?_,hwidth⟩
    rcases hrows with ⟨hb0,hsource,hmem⟩ | ⟨hb11,hsource,hmem⟩
    · have hbase : 2 * m + 9 ≤ L := by
        rcases hwidth with ⟨_,hw⟩ | ⟨hbad,_⟩
        · exact hw
        · omega
      have hsharp := AZeroTailMod11.actual_zero_follower_widths
        (t - 2) L m f (by omega) hf hbase hmem
      have hcols := selected_next_columns t L e f (by omega) he hf
      have hafter := selected_current_columns t L d e (by omega) hcan he hce
      have hqa : Admissible (L - 1) (columnSum f (L - 1)) :=
        NormalizationBridge.canonical_admissible _ _ _ hf
      have hra : Admissible L (columnSum e L) :=
        NormalizationBridge.canonical_admissible _ _ _ he
      have hstrengthen (hbase11 : 2 * m + 11 ≤ L) : 2 * m + 12 ≤ L :=
        AZeroTailBinaryCenter.zero_follower_binary_width
          (columnSum f (L - 1)) (columnSum e L) (columnSum d L) L m
          hqa hra hcf hce hcols hafter hbinary hbase11 hmem
      refine Or.inl ⟨hb0,hsource,hmem,?_⟩
      rcases hsharp with h55 | h514 | h145 | h1414
      · exact Or.inl ⟨h55.1,hstrengthen h55.2⟩
      · exact Or.inr (Or.inl ⟨h514.1,hstrengthen h514.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h145.1,hstrengthen h145.2⟩))
      · have hzeroFourteen :
            wordPrefix (columnSum f (L - 1)) (m + 5) =
              ZeroGapAFull.zeroFourteen m := by
          simpa [ZeroGapASecond.join,ZeroGapAFull.zeroFourteen,
            List.replicate_succ] using h1414
        have hw := EvenPrefixWidth.first_hit_zeroFourteen_predecessor_width
          t L m f (by omega) hf hzeroFourteen hfirst
        exact Or.inr (Or.inr (Or.inr ⟨h1414,hw⟩))
    · have hbase : 2 * m + 10 ≤ L := by
        rcases hwidth with ⟨hbad,_⟩ | ⟨_,hw⟩
        · omega
        · exact hw
      have hcols := selected_next_columns t L e f (by omega) he hf
      have htail : columnSum e L (m + 4) = 15 := by
        have hv := ZeroGapBWhole.prefix_value (columnSum e L) (m + 5)
          (ZeroGapA.source m 15) hsource (m + 4) (by omega)
        have hv' : (ZeroGapA.source m 15).getD (m + 4) 0 = 15 := by
          change (List.replicate m 0 ++ [5,15]).getD (m + 1) 0 = 15
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp)]
          rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
        exact hv.trans hv'
      have hnext : nextColumns (columnSum f (L - 1)) (L - 1) (m + 4) = 15 :=
        (hcols (m + 4) (by omega)).trans htail
      have hw := AZeroTailMod11.actual_eleven_follower_width
        (t - 2) L m f (by omega) hf hbase hmem hnext
      exact Or.inr ⟨hb11,hsource,hmem,hw⟩
  · exact Or.inr hB

#print axioms actual_first_hit_overflow_sharp_frontier

end Direct196Overflow.FirstHitSharpFrontier
