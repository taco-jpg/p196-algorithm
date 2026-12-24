import P196.Direct196Overflow.FirstHitNonfullCoverage
import P196.Direct196Overflow.ASecondZeroSurvivors

/-!
Retain the actual A second-predecessor zero-row constraints in the
nonfull first-palindrome coverage. The time-(t-1) predecessor selected by
coverage is reused directly. Its own actual predecessor supplies the
time-(t-2) row; no alternate canonical witness or occurrence is assumed.
The entire B clause and every surviving width/follower bound are
unchanged. The final overflowing step remains an explicit premise.
-/
namespace Direct196Overflow.FirstHitZeroFrontier

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

theorem actual_first_hit_overflow_zero_frontier (t L : Nat) (d : Nat → Nat)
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
              ASecondZeroSurvivors.rowsZeroSurvivors m) ∨
         (b = 11 ∧
            wordPrefix (columnSum e L) (m + 5) = ZeroGapA.source m 15 ∧
            wordPrefix (columnSum f (L - 1)) (m + 5) ∈
              ASecondZeroSurvivors.rowsElevenSurvivors m)) ∧
        ((b = 0 ∧ 2 * m + 9 ≤ L) ∨
         (b = 11 ∧ 2 * m + 10 ≤ L))) ∨
    (∃ m, 4 ≤ m ∧ m + 4 ≤ L ∧
      wordPrefix (columnSum d L) (m + 4) = ZeroGapB.target m 11 ∧
      ∃ e : Nat → Nat,
        Canonical (orbit 196 (t - 1)) e L ∧
        DecimalDigits.carry (columnSum e L) L = 0 ∧
        wordPrefix (columnSum e L) (m + 4) = ZeroGapB.source m ∧
        2 * m + 8 ≤ L) := by
  rcases FirstHitNonfullCoverage.actual_first_hit_overflow_nonfull_coverage
      t L d ht hcan hc hfirst hpal with hA | hB
  · obtain ⟨m,b,hm,hb,hfit,hprefix,e,he,hce,hsource,hwidth⟩ := hA
    have hbound : m + 6 ≤ L := by
      rcases hwidth with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
    have htime : (t - 1) - 1 = t - 2 := by omega
    refine Or.inl ⟨m,b,hm,hb,hfit,hprefix,?_⟩
    rcases hsource with ⟨hb0,hsource⟩ | ⟨hb11,hsource⟩
    · obtain ⟨f,hf,hcf,hhf,hfamilies⟩ :=
        ASecondZeroSurvivors.previous_source_zero_rows (t - 1) L m 10 e
          (by omega) (by omega) hbound he (Or.inl rfl) hsource
      have hf' : Canonical (orbit 196 (t - 2)) f (L - 1) := by
        simpa only [htime] using hf
      have hmem : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
          ASecondZeroSurvivors.rowsZeroSurvivors m := by
        rcases hfamilies with ⟨_,h⟩ | ⟨hbad,_⟩
        · exact h
        · omega
      exact ⟨e,f,he,hce,hf',hcf,hhf,
        Or.inl ⟨hb0,hsource,hmem⟩,hwidth⟩
    · obtain ⟨f,hf,hcf,hhf,hfamilies⟩ :=
        ASecondZeroSurvivors.previous_source_zero_rows (t - 1) L m 15 e
          (by omega) (by omega) hbound he (Or.inr rfl) hsource
      have hf' : Canonical (orbit 196 (t - 2)) f (L - 1) := by
        simpa only [htime] using hf
      have hmem : wordPrefix (columnSum f (L - 1)) (m + 5) ∈
          ASecondZeroSurvivors.rowsElevenSurvivors m := by
        rcases hfamilies with ⟨hbad,_⟩ | ⟨_,h⟩
        · omega
        · exact h
      exact ⟨e,f,he,hce,hf',hcf,hhf,
        Or.inr ⟨hb11,hsource,hmem⟩,hwidth⟩
  · exact Or.inr hB

#print axioms actual_first_hit_overflow_zero_frontier

end Direct196Overflow.FirstHitZeroFrontier
