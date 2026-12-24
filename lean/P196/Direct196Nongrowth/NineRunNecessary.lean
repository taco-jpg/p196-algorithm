import P196.PaperBandBudgets.Spacers

/-! Necessary critical-run structure before an overflowing step whose
complete successor paired word has every coefficient at most nine. -/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

/-- An internal maximal nine-run before a globally small overflowing
successor has two high flanks, or is a singleton between two zeroes.
The successor bounds range over the actual overflowing width `L + 1`. -/
theorem overflow_small_nine_run_necessary (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hg : carry q L = 1)
    (hsmall : ∀ i, i < L + 1 → nextColumns q L i ≤ 9)
    (hr : MaximalRun q L 9 a b) (hal : 0 < a) (hbr : b < L) :
    (10 ≤ q (a - 1) ∧ 10 ≤ q b) ∨
      (b = a + 1 ∧ q (a - 1) = 0 ∧ q b = 0) := by
  have hab := hr.1
  obtain ⟨hleft, hright⟩ := nine_overflow_boundaries q L a b ha hr hal hbr hg
  have hsmallLeft := hsmall a (by omega)
  have hsmallRight := hsmall b (by omega)
  by_cases hp : 10 ≤ q (a - 1)
  · by_cases ht : 10 ≤ q b
    · exact Or.inl ⟨hp, ht⟩
    · have hkp : kap (q (a - 1)) = 1 := if_pos hp
      have hkt : kap (q b) = 0 := if_neg ht
      rw [hkp, hkt] at hright
      omega
  · by_cases ht : 10 ≤ q b
    · have hkp : kap (q (a - 1)) = 0 := if_neg hp
      have hkt : kap (q b) = 1 := if_pos ht
      rw [hkp, hkt] at hleft
      omega
    · have hkp : kap (q (a - 1)) = 0 := if_neg hp
      have hkt : kap (q b) = 0 := if_neg ht
      rw [hkp, hkt] at hleft hright
      have hz : q (a - 1) = 0 ∧ q b = 0 := by omega
      have hlen : b = a + 1 := by
        apply Classical.byContradiction
        intro hne
        have hsize : a + 1 < b := by omega
        have hrun := nine_run_overflow q L a b ha hr.1 hr.2.1 hr.2.2.1 hg
        obtain ⟨hcarryLeft, hcarryRight⟩ := nine_flank_carries q L a b ha hr hal hbr
        have hcol := hrun (a + 1) (by omega) hsize
        rw [hcarryLeft, hcarryRight, hkp, hkt] at hcol
        have hsmallInterior := hsmall (a + 1) (by omega)
        omega
      exact Or.inr ⟨hlen, hz⟩

#print axioms Direct196Nongrowth.overflow_small_nine_run_necessary

end Direct196Nongrowth
