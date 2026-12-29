import P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar
import P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical
import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
import P196.Actual196TwoFourteenPZeroAOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
Retain the entire previous Q->U eighth-output bound and older B ports.
The original B->S edge excludes only Q5=1/S5=10 when SAME U6<=1. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightAncestorPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar
open P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenEightEightTwoAncestorFifths (s q : Nat → Nat) (J K : Nat) : Prop :=
  q 5 = 10 ∧ carry q 6 = 1 ∧ carry q (K - 5) = 1 ∧
  carry s (J - 6) = 1 ∧
  ((q 4 = 7 ∧ s 4 = 13 ∧ s 5 = 4 ∧ carry s 6 = 0) ∨
   (q 4 = 16 ∧ s 4 = 17 ∧ s 5 = 14 ∧ carry s 6 = 1))

private theorem ten_selected_ancestor_pairs
    (a q s x y z p : Nat)
    (h : TenElevenAncestorCases a q s x y z p) (ha : a = 10) :
    (q = 7 ∧ s = 13 ∧ z = 0) ∨ (q = 16 ∧ s = 17 ∧ z = 1) := by
  rcases h with h9 | h10 | h11 | h12 | h13
  · have hA := h9.1
    omega
  · rcases h10.2 with hLow | hHigh
    · exact Or.inl ⟨hLow.1, hLow.2.1, hLow.2.2.2.1⟩
    · exact Or.inr ⟨hHigh.1, hHigh.2.1, hHigh.2.2.2.1⟩
  · have hA := h11.1
    omega
  · have hA := h12.1
    omega
  · have hA := h13.1
    omega

private theorem fifth_reverse_index (H : Nat) (hH : 7 ≤ H) :
    H - 5 + 1 = H - 4 := by omega

theorem physical_ten_eight_eight_two_ancestors
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s) (hq : Admissible K q)
    (hH : 7 ≤ H) (hJH : J = H + 1)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hBPorts : TenElevenGrowingPorts b H)
    (hU4 : u 4 = 10) (hU5 : u 5 = 8) (hSmall : u 6 ≤ 1) :
    ((AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧
      q 5 = 1 + 9 * carry q (K - 5) ∧
      carry q 6 = carry q (K - 5) ∧ u 6 ≤ 11) ∧
    TenElevenGrowingPorts b H ∧ TenEightEightTwoAncestorFifths s q J K := by
  have hSavedB := hBPorts
  have hKJ : K = J := hHistory.2.2.2.1
  have hJ7 : 7 ≤ J := by
    rw [hJH]
    exact Nat.le_trans hH (Nat.le_succ H)
  have hK7 : 7 ≤ K := by
    rw [hKJ]
    exact hJ7
  have hPrior := physical_ten_ancestor_eight_upper s q u J K L
    hq hK7 hHistory hAncestor hU4 hU5
  have hQ5 := hPrior.2.1
  have hQL6 := hPrior.2.2.1
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, hSL5, _hQB4,
    _hS4Eq, _hU4Eq, hCases, _hHigh⟩ := hAncestor
  obtain ⟨_hSOut3, _hRange, _hB3, _hBL4, _hBL3, _hZero,
    hB4Raw, hBL5, _hBB3, _hBB4, _hBoundary, hSLower, _hSUpper⟩ := hBPorts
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
  have hFlatS : carry s J = 0 := hS.1
  have hGrowQ : carry q K = 1 := hQ.1
  have hS4Lower : s 4 ≤ s 5 + 10 := by
    simpa only [hBS 4 h4J, hBS 5 h5J] using hSLower
  have hB4 : b 4 = (s 4 - 9) + 9 * carry b (H - 4) := by
    simpa only [hBS 4 h4J] using hB4Raw
  have hFourth := ten_selected_ancestor_pairs (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases hU4
  have hSBack5 : carry s (J - 5) =
      (s 5 + carry s (J - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 5 h5J hs.2.2.2.1).2
  have hSQ5 : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL5] using
      (hSQ 5 h5K).symm.trans
        (folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hFlatS)
  have hQB5Bit := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hSB6Bit := carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6)
  have hRows := flat_one_ten_ancestor_sources (q 4) (s 4) (q 5) (s 5)
    (carry s (J - 5)) (carry q (K - 5)) (carry s (J - 6))
    hFourth hS4Lower hQB5Bit hSB6Bit hQ5 hSBack5 hSQ5
  rcases hRows with hFour | hOne | hFourteen
  · obtain ⟨hQ4, hS4, hQTen, hS5, hQB5, hSB6⟩ := hFour
    have hQL6One : carry q 6 = 1 := hQL6.trans hQB5
    have hSL6Zero : carry s 6 = 0 := by
      change (s 5 + carry s 5) / 10 = 0
      rw [hS5, hSL5]
    exact ⟨hPrior, hSavedB, hQTen, hQL6One, hQB5, hSB6,
      Or.inl ⟨hQ4, hS4, hS5, hSL6Zero⟩⟩
  · obtain ⟨_hQ4, hS4, hQOne, hS5, hQB5, hSB6⟩ := hOne
    apply False.elim
    have hQL6Zero : carry q 6 = 0 := hQL6.trans hQB5
    have hSL6One : carry s 6 = 1 := by
      change (s 5 + carry s 5) / 10 = 1
      rw [hS5, hSL5]
    have hBPrev5 : b (5 - 1) = 8 + 9 * carry b (H - 4) := by
      simpa only [hS4, Nat.reduceSub] using hB4
    have hBUpper5 : carry b (H - 5 + 1) = carry b (H - 4) := by
      rw [fifth_reverse_index H hH]
    have hBOut5 : nextColumns b H 5 = 8 + 2 := (hBS 5 h5J).trans hS5
    have hBB4Bit := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
    have hBB5Bit := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
    have hBB6Bit := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
    have hBNext := growing_actual_interior_balance b H 5 8 2
      (carry b (H - 4)) hb (by decide) h5H hGrowB
      (by decide) (by decide) (Nat.lt_succ_of_le hBB4Bit)
      hBPrev5 hBL5 hBUpper5 hBOut5
    have hB5 : b 5 = 2 + 9 * carry b (H - 5) := hBNext.1
    have hBL6 : carry b 6 = carry b (H - 5) := hBNext.2
    have hBBack5 : carry b (H - 5) =
        (b 5 + carry b (H - 6)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
    have hBDelay6 : extended b H (H - 6) =
        (b 5 + carry b (H - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_delay_update b H 5 h5H hb.2.2.2.1
    have hBPrevious6 : SevenColumn.carry
        (2 + 9 * carry b (H - 5)) (carry b (H - 6)) = carry b (H - 5) := by
      change (2 + 9 * carry b (H - 5) + carry b (H - 6)) / 10 =
        carry b (H - 5)
      rw [← hB5]
      exact hBBack5.symm
    have hBOutput6 : s 6 =
        SevenColumn.lowDigit (b 6) (carry b (H - 5)) +
        SevenColumn.lowDigit (2 + 9 * carry b (H - 5)) (carry b (H - 6)) := by
      simpa only [SevenColumn.lowDigit, hBL6, hBDelay6, hB5] using
        (hBS 6 h6J).symm.trans (folded_emission_overflow b H 6 h6H hGrowB)
    have hBound := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      2 (carry b (H - 5)) (s 6) (b 6) (carry b (H - 6))
      (Nat.lt_succ_of_le hBB5Bit) (Nat.lt_succ_of_le hBB6Bit)
      hBPrevious6 hBOutput6
    have hS6Lower : 1 ≤ s 6 := Nat.le_of_succ_le_succ hBound.1
    have hSBack6 : 0 = (s 6 + carry s (J - 7)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hSB6] using
        (folded_carry_transition s J 6 h6J hs.2.2.2.1).2
    have hSQ6 : q 6 = (s 6 + 1) % 10 + (s 6 + carry s (J - 7)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd, hSL6One] using
        (hSQ 6 h6K).symm.trans
          (folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hFlatS)
    have hQBack6 : carry q (K - 6) =
        (q 6 + carry q (K - 7)) / 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
    have hQDelay6 : extended q K (K - 6) =
        (q 5 + carry q (K - 6)) % 10 := by
      simpa only [Nat.sub_sub, Nat.reduceAdd] using
        folded_delay_update q K 5 h5K hq.2.2.2.1
    have hQU6 : u 6 = q 6 % 10 +
        (1 + (q 6 + carry q (K - 7)) / 10) % 10 := by
      simpa only [hQL6Zero, Nat.add_zero, hQDelay6, hQOne, hQBack6] using
        (hQU 6 h6L).symm.trans (folded_emission_overflow q K 6 h6K hGrowQ)
    have hTwo := flat_one_then_growing_one_lower_two
      (s 6) (q 6) (u 6) (carry s (J - 7)) (carry q (K - 7))
      hS6Lower
      (carry_bounded s J hs.2.2.1 (J - 7) (Nat.sub_le J 7))
      (carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7))
      hSBack6 hSQ6 hQU6
    exact Nat.not_succ_le_self 1 (Nat.le_trans hTwo hSmall)
  · obtain ⟨hQ4, hS4, hQTen, hS5, hQB5, hSB6⟩ := hFourteen
    have hQL6One : carry q 6 = 1 := hQL6.trans hQB5
    have hSL6One : carry s 6 = 1 := by
      change (s 5 + carry s 5) / 10 = 1
      rw [hS5, hSL5]
    exact ⟨hPrior, hSavedB, hQTen, hQL6One, hQB5, hSB6,
      Or.inr ⟨hQ4, hS4, hS5, hSL6One⟩⟩

#print axioms physical_ten_eight_eight_two_ancestors
end P196.Direct196Nongrowth.Earlier000TenEightEightAncestorPhysical
