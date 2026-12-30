import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED. Original growing Q->U edge.
Reuse accepted source balance and output bounds, with exact active indices. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh
open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_four_five_growing_seventh
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hK : 8 ≤ K) (hLK : L = K + 1)
    (hGrow : carry q K = 1)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ5 : q 5 = 4) (hQL6 : carry q 6 = 0)
    (hQB5 : carry q (K - 5) = 0) (hU6 : u 6 = 5) :
    q 6 = 1 + 9 * carry q (K - 6) ∧
    carry q 7 = carry q (K - 6) ∧ u 7 ≤ 11 ∧
    (u 7 = 9 →
      q 7 = 8 + 9 * carry q (K - 7) ∧
      carry q 8 = carry q (K - 7)) := by
  have h5K : 5 < K := by omega
  have h6K : 6 < K := by omega
  have h7K : 7 < K := by omega
  have h6L : 6 < L := by omega
  have h7L : 7 < L := by omega
  have hz6 : carry q (K - 6) < 2 :=
    Nat.lt_succ_of_le (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
  have hz7 : carry q (K - 7) < 2 :=
    Nat.lt_succ_of_le (carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7))
  have hz8 : carry q (K - 8) < 2 :=
    Nat.lt_succ_of_le (carry_bounded q K hq.2.2.1 (K - 8) (Nat.sub_le K 8))
  have ha6 : q 6 < 19 := Nat.lt_succ_of_le (hq.2.2.1 6 h6K)
  have ha7 : q 7 < 19 := Nat.lt_succ_of_le (hq.2.2.1 7 h7K)
  have hPrev5 : 0 = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQB5] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hy6 : SevenColumn.carry (4 + 9 * 0) (carry q (K - 6)) = 0 := by
    simpa only [SevenColumn.carry, Nat.mul_zero, Nat.add_zero, hQ5] using hPrev5.symm
  have hDelay6 : extended q K (K - 6) = (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hEmit6 : 4 + 1 = SevenColumn.lowDigit (q 6) 0 +
      SevenColumn.lowDigit (4 + 9 * 0) (carry q (K - 6)) := by
    simpa only [SevenColumn.lowDigit, Nat.mul_zero, Nat.add_zero,
      hQL6, hDelay6, hQ5, hU6] using
      (hMap 6 h6L).symm.trans (folded_emission_overflow q K 6 h6K hGrow)
  have hRev6 : SevenColumn.carry (q 6) (carry q (K - 7)) =
      carry q (K - 6) := by
    simpa only [SevenColumn.carry, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2.symm
  have hSource := growing_source_balance 4 1 0 (q 6)
    (carry q (K - 6)) (carry q (K - 7))
    (by decide) (by decide) (by decide) ha6 hz6 hz7 hy6 hEmit6 hRev6
  have hQL7 : carry q 7 = carry q (K - 6) := by
    change (q 6 + carry q 6) / 10 = carry q (K - 6)
    simpa only [hQL6, SevenColumn.carry] using hSource.2
  have hy7 : SevenColumn.carry (1 + 9 * carry q (K - 6))
      (carry q (K - 7)) = carry q (K - 6) := by
    simpa only [hSource.1] using hRev6
  have hDelay7 : extended q K (K - 7) = (q 6 + carry q (K - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 6 h6K hq.2.2.2.1
  have hEmit7 : u 7 = SevenColumn.lowDigit (q 7) (carry q (K - 6)) +
      SevenColumn.lowDigit (1 + 9 * carry q (K - 6)) (carry q (K - 7)) := by
    simpa only [SevenColumn.lowDigit, hQL7, hDelay7, hSource.1] using
      (hMap 7 h7L).symm.trans (folded_emission_overflow q K 7 h7K hGrow)
  have hBounds := growing_output_bounds 1 (carry q (K - 6)) (u 7) (q 7)
    (carry q (K - 7)) hz6 hz7 hy7 hEmit7
  refine ⟨hSource.1, hQL7, ?_, ?_⟩
  · exact hBounds.2
  · intro hU7
    have hRev7 : SevenColumn.carry (q 7) (carry q (K - 8)) =
        carry q (K - 7) := by
      simpa only [SevenColumn.carry, Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition q K 7 h7K hq.2.2.2.1).2.symm
    have hNine := growing_source_balance 1 8 (carry q (K - 6)) (q 7)
      (carry q (K - 7)) (carry q (K - 8))
      (by decide) (by decide) hz6 ha7 hz7 hz8 hy7
      (by simpa only [hU7] using hEmit7) hRev7
    refine ⟨hNine.1, ?_⟩
    change (q 7 + carry q 7) / 10 = carry q (K - 7)
    simpa only [hQL7, SevenColumn.carry] using hNine.2

#print axioms physical_four_five_growing_seventh
end P196.Direct196Nongrowth.Earlier000TenOneSixTenAncestorSeventh
