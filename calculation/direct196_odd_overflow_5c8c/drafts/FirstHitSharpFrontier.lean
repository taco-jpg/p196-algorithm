import P196.Direct196Overflow.FirstHitZeroFrontier
import P196.Direct196Overflow.AZeroTailResidue
import P196.Direct196Overflow.EvenPrefixWidth

/-!
Sharpen only the A widths in the existing first-hit zero frontier.
Both canonical predecessors are the witnesses already selected by that
frontier. The residue exclusions apply to the same time-(t-2) source;
the all-even tail also uses its inherited first-hit nonpalindrome fact.
Every original follower, row-membership and width condition is retained.
The entire B clause is unchanged. No additional predecessor is selected.
-/
namespace Direct196Overflow.FirstHitSharpFrontier

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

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
                ZeroGapASecond.join [14,14,0] m 0 [5,5] ∧ 2 * m + 11 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [5,14] ∧ 2 * m + 10 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,5] ∧ 2 * m + 11 ≤ L) ∨
             (wordPrefix (columnSum f (L - 1)) (m + 5) =
                ZeroGapASecond.join [14,14,0] m 0 [14,14] ∧ 2 * m + 13 ≤ L))) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m ∧ 2 * m + 12 ≤ L)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L) := by
  rcases FirstHitZeroFrontier.actual_first_hit_overflow_zero_frontier
      t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,hrows,hwidth⟩ := hA
    refine Or.inl ⟨m,b,hm,hb,hfit,hprefix,e,f,he,hce,hf,hcf,hhf,?_,hwidth⟩
    rcases hrows with ⟨hb0,hsource,hmem⟩ | ⟨hb11,hsource,hmem⟩
    · have hbase : 2 * m + 9 ≤ L := by
        rcases hwidth with ⟨_,hw⟩ | ⟨hbad,_⟩
        · exact hw
        · omega
      have hsharp := AZeroTailResidue.actual_zero_follower_widths
        (t - 2) L m f hf hbase hmem
      refine Or.inl ⟨hb0,hsource,hmem,?_⟩
      rcases hsharp with h55 | h514 | h145 | h1414
      · exact Or.inl h55
      · exact Or.inr (Or.inl h514)
      · exact Or.inr (Or.inr (Or.inl h145))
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
      have hw := AZeroTailResidue.actual_eleven_follower_width
        (t - 2) L m f hf hbase hmem
      exact Or.inr ⟨hb11,hsource,hmem,hw⟩
  · exact Or.inr hB

#print axioms actual_first_hit_overflow_sharp_frontier

end Direct196Overflow.FirstHitSharpFrontier
