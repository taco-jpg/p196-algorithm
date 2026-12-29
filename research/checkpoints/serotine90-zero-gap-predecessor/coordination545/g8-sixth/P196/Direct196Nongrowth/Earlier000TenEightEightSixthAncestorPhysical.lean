import P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar
import P196.Direct196Nongrowth.Earlier000TenEightEightAncestorPhysical
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

/-! SOURCE_ONLY_UNCOMPILED.
Retain the complete SAME two-ancestor physical contract.
The original older minimum-output edge cuts only the low-side S6=14 row.
The zero U6 arm uses the accepted nine-tail theorem at original Q index6. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenEightEightAncestorPhysical
open P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenEightEightAncestorContract
    (b s q u : Nat → Nat) (H J K L : Nat) : Prop :=
  ((AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧
      q 5 = 1 + 9 * carry q (K - 5) ∧
      carry q 6 = carry q (K - 5) ∧ u 6 ≤ 11) ∧
    TenElevenGrowingPorts b H ∧ TenEightEightTwoAncestorFifths s q J K

private theorem ten_bit_mod (z : Nat) (hz : z ≤ 1) :
    (10 + z) % 10 = z := by omega

private theorem bit_one_of_ne_zero (z : Nat) (hz : z ≤ 1) (hZero : z ≠ 0) :
    z = 1 := by omega

theorem physical_ten_eight_eight_sixth_ancestors
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPrior : TenEightEightAncestorContract b s q u H J K L)
    (hSmall : u 6 ≤ 1) :
    TenEightEightAncestorContract b s q u H J K L ∧
    (s 5 = 4 → b 5 = 9 * carry b (H - 5) ∧
      carry b 6 = carry b (H - 5) ∧ s 6 ≤ 10) ∧
    TenEightEightSixthRows (s 5) (s 6) (q 6) (u 6)
      (carry q (K - 6)) (carry s (J - 7)) (carry q (K - 7)) ∧
    (u 6 = 0 → carry u (L - 7) = 1) := by
  have hSaved := hPrior
  have hHistory : AncestorHistory s q u J K L := hPrior.1.1.1
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  obtain ⟨hQ5, hQL6, _hQB5, hSB6, hChoices⟩ := hPrior.2.2
  obtain ⟨_hOut3, _hRange, _hB3, _hBL4, _hBL3, _hZero,
    hB4Raw, hBL5, _hBB3, _hBB4, _hBoundary, _hLower, _hUpper⟩ := hPrior.2.1
  have hJ7 : 7 ≤ J := by
    rw [hJH]
    exact Nat.le_trans hH (Nat.le_succ H)
  have hK7 : 7 ≤ K := by
    rw [hKJ]
    exact hJ7
  have h4H : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 7) hH
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 7) hH
  have h6H : 6 < H := Nat.lt_of_lt_of_le (by decide : 6 < 7) hH
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 7) hJ7
  have h5J : 5 < J := Nat.lt_of_lt_of_le (by decide : 5 < 7) hJ7
  have h6J : 6 < J := Nat.lt_of_lt_of_le (by decide : 6 < 7) hJ7
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 7) hK7
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK7
  have hKL : K ≤ L := by
    rw [hLK]
    exact Nat.le_succ K
  have h6L : 6 < L := Nat.lt_of_lt_of_le h6K hKL
  have hGrowQ : carry q K = 1 := hQ.1
  have hFlatS : carry s J = 0 := hS.1
  have hB4 : b 4 = (s 4 - 9) + 9 * carry b (H - 4) := by
    simpa only [hBS 4 h4J] using hB4Raw
  have hBB4 := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBB5 := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBB6 := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hMinimum : s 5 = 4 → b 5 = 9 * carry b (H - 5) ∧
      carry b 6 = carry b (H - 5) ∧ s 6 ≤ 10 := by
    intro hS5
    have hS4 : s 4 = 13 := by
      rcases hChoices with hLow | hHigh
      · exact hLow.2.1
      · exact False.elim ((by decide : (14 : Nat) ≠ 4)
          (hHigh.2.2.1.symm.trans hS5))
    have hB4Four : b 4 = 4 + 9 * carry b (H - 4) := by
      simpa only [hS4, Nat.reduceSub] using hB4
    have hBBack5 : carry b (H - 5) =
        (b 5 + carry b (H - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
    have hBDelay5 : extended b H (H - 5) =
        (b 4 + carry b (H - 5)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_delay_update b H 4 h4H hb.2.2.2.1
    have hBEmit5 : 4 = (b 5 + carry b (H - 4)) % 10 +
        (4 + 9 * carry b (H - 4) + carry b (H - 5)) % 10 := by
      simpa only [hBL5, hBDelay5, hB4Four] using
        hS5.symm.trans ((hBS 5 h5J).symm.trans
          (folded_emission_overflow b H 5 h5H hGrowB))
    have hBoundary := four_minimum_boundary_source (b 5)
      (carry b (H - 4)) (carry b (H - 5)) (carry b (H - 6))
      (hb.2.2.1 5 h5H) hBB4 hBB5 hBBack5 hBEmit5
    have hBL6 : carry b 6 = carry b (H - 5) := by
      change (b 5 + carry b 5) / 10 = carry b (H - 5)
      rw [hBL5]
      exact hBoundary.2
    have hBDelay6 : extended b H (H - 6) =
        (b 5 + carry b (H - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_delay_update b H 5 h5H hb.2.2.2.1
    have hBPrevious6 : SevenColumn.carry
        (0 + 9 * carry b (H - 5)) (carry b (H - 6)) = carry b (H - 5) := by
      simpa only [SevenColumn.carry, Nat.zero_add, hBoundary.1] using hBBack5.symm
    have hBOutput6 : s 6 =
        SevenColumn.lowDigit (b 6) (carry b (H - 5)) +
        SevenColumn.lowDigit (0 + 9 * carry b (H - 5)) (carry b (H - 6)) := by
      simpa only [SevenColumn.lowDigit, Nat.zero_add, hBDelay6, hBL6, hBoundary.1] using
        (hBS 6 h6J).symm.trans (folded_emission_overflow b H 6 h6H hGrowB)
    have hBounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      0 (carry b (H - 5)) (s 6) (b 6) (carry b (H - 6))
      (Nat.lt_succ_of_le hBB5) (Nat.lt_succ_of_le hBB6)
      hBPrevious6 hBOutput6
    exact ⟨hBoundary.1, hBL6, hBounds.2⟩
  have hSide : (s 5 = 4 ∧ carry s 6 = 0 ∧ s 6 ≤ 10) ∨
      (s 5 = 14 ∧ carry s 6 = 1) := by
    rcases hChoices with hLow | hHigh
    · exact Or.inl ⟨hLow.2.2.1, hLow.2.2.2, (hMinimum hLow.2.2.1).2.2⟩
    · exact Or.inr ⟨hHigh.2.2.1, hHigh.2.2.2⟩
  have hSBack6 : 1 = (s 6 + carry s (J - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSB6] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).2
  have hSQ6 : q 6 = (s 6 + carry s 6) % 10 +
      (s 6 + carry s (J - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (hSQ 6 h6K).symm.trans
        (folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hFlatS)
  have hQBack6 : carry q (K - 6) = (q 6 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hQB6 := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hQDelay6 : extended q K (K - 6) = carry q (K - 6) := by
    have hDelay : extended q K (K - 6) = (10 + carry q (K - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hQ5] using
        folded_delay_update q K 5 h5K hq.2.2.2.1
    exact hDelay.trans (ten_bit_mod _ hQB6)
  have hQU6 : u 6 = (q 6 + 1) % 10 + carry q (K - 6) := by
    simpa only [hQL6, hQDelay6] using
      (hQU 6 h6L).symm.trans (folded_emission_overflow q K 6 h6K hGrowQ)
  have hRows := matched_sixth_ancestor_rows
    (s 5) (s 6) (q 6) (u 6) (carry s 6)
    (carry s (J - 7)) (carry q (K - 7)) (carry q (K - 6))
    hSide (hs.2.2.1 6 h6J) (hq.2.2.1 6 h6K)
    (carry_bounded s J hs.2.2.1 (J - 7) (Nat.sub_le J 7))
    (carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7))
    hSBack6 hSQ6 hQBack6 hQU6 hSmall
  have hZeroOutput : u 6 = 0 → carry u (L - 7) = 1 := by
    intro hU0
    have hNine : q 6 = 9 ∧ carry q (K - 7) = 0 := by
      rcases hRows with hA0 | hA9 | hB0 | hB9
      · exact False.elim ((by decide : (1 : Nat) ≠ 0)
          (hA0.2.2.2.1.symm.trans hU0))
      · exact ⟨hA9.2.2.1, hA9.2.2.2.2.1.trans (hA9.2.2.2.1.symm.trans hU0)⟩
      · exact False.elim ((by decide : (1 : Nat) ≠ 0)
          (hB0.2.2.2.1.symm.trans hU0))
      · exact ⟨hB9.2.2.1, hB9.2.2.2.2.1.trans (hB9.2.2.2.1.symm.trans hU0)⟩
    have hQL7 : carry q 7 = 1 := by
      change (q 6 + carry q 6) / 10 = 1
      rw [hNine.1, hQL6]
    have hHead : q 0 ≠ 9 := by
      intro hNineHead
      have hTen : q 0 = 10 := hQ.2.2.1
      exact (by decide : (10 : Nat) ≠ 9) (hTen.symm.trans hNineHead)
    have hUBit := carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7)
    have hNotZero : carry u (L - 7) ≠ 0 := by
      intro hZero
      exact growing_nine_tail_from_index q u K L 6 hq hu hLK h6K
        hGrowQ hQU hHead hNine.1 hQL7 hNine.2 hZero
    exact bit_one_of_ne_zero _ hUBit hNotZero
  exact ⟨hSaved, hMinimum, hRows, hZeroOutput⟩

#print axioms physical_ten_eight_eight_sixth_ancestors
end P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorPhysical
