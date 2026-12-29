import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
SAME S -> Q -> U fifth-column refinement for the retained U3=13 branch.
The interior target differences6/7/8 reuse growing_source_balance.
Only the two boundary outputs12/13 need additional scalar arithmetic.
The full original history and fourth-profile results are retained. -/
namespace P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def TenElevenAncestorCases (a q s x y z low : Nat) : Prop :=
  (a = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (a = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (a = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)

def TenElevenAncestorFifth (s q u : Nat → Nat) (J K : Nat) : Prop :=
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  TenElevenAncestorCases (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)

private theorem bit_cases (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by omega

private theorem middle_sources
    (a q x y : Nat) (ha9 : 9 ≤ a) (ha11 : a ≤ 11)
    (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : x = (q + y) / 10)
    (hEmit : a = q % 10 + (3 + x) % 10) :
    q = (a - 3) + 9 * x ∧ q / 10 = x := by
  have hB : 1 ≤ a - 3 := by omega
  have hB8 : a - 3 ≤ 8 := by omega
  have hA : 3 + (a - 3) = a := by omega
  have hPrev : SevenColumn.carry (3 + 9 * 0) x = 0 := by
    change (3 + 9 * 0 + x) / 10 = 0
    omega
  have hValue : 3 + (a - 3) =
      SevenColumn.lowDigit q 0 + SevenColumn.lowDigit (3 + 9 * 0) x := by
    simpa only [hA, SevenColumn.lowDigit, Nat.mul_zero, Nat.add_zero] using hEmit
  have hReverse : SevenColumn.carry q y = x := hBack.symm
  have h := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    3 (a - 3) 0 q x y hB hB8 (by decide)
    (by omega) (by omega) (by omega) hPrev hValue hReverse
  simpa only [SevenColumn.carry, Nat.add_zero] using h

private theorem twelve_sources
    (q x y : Nat) (_hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : x = (q + y) / 10)
    (hEmit : 12 = q % 10 + (3 + x) % 10) :
    (q = 9 ∧ x = 0 ∧ y = 0 ∧ q / 10 = 0) ∨
    (q = 18 ∧ x = 1 ∧ q / 10 = 1) := by
  have hDivision := Nat.mod_add_div q 10
  rcases bit_cases x hx with hZero | hOne
  · left
    rw [hZero] at hEmit hBack
    simp only [Nat.add_zero, Nat.reduceMod] at hEmit
    exact ⟨by omega, hZero, by omega, by omega⟩
  · right
    rw [hOne] at hEmit hBack
    simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
    exact ⟨by omega, hOne, by omega⟩

private theorem thirteen_sources
    (q x y : Nat) (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : x = (q + y) / 10)
    (hEmit : 13 = q % 10 + (3 + x) % 10) :
    q = 9 ∧ x = 1 ∧ y = 1 ∧ q / 10 = 0 := by
  have hDivision := Nat.mod_add_div q 10
  have hResidue := Nat.mod_lt q (by decide : 0 < 10)
  rcases bit_cases x hx with hZero | hOne
  · rw [hZero] at hEmit
    simp only [Nat.add_zero, Nat.reduceMod] at hEmit
    omega
  · rw [hOne] at hEmit hBack
    simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
    exact ⟨by omega, hOne, by omega, by omega⟩

private theorem scalar_cases
    (a q s x y z low : Nat)
    (hRange : 9 ≤ a ∧ a ≤ 13) (hq : q ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBack : x = (q + y) / 10)
    (hEmit : a = q % 10 + (3 + x) % 10)
    (hFlat : q + 20 = 2 * s + 1 + z)
    (hLow : low = q / 10) :
    TenElevenAncestorCases a q s x y z low := by
  have hCases : a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega
  rcases hCases with rfl | rfl | rfl | rfl | rfl
  · have h := middle_sources 9 q x y (by decide) (by decide) hq hx hy hBack hEmit
    apply Or.inl
    refine ⟨rfl, ?_⟩
    rcases bit_cases x hx with hZero | hOne
    · left
      exact ⟨by omega, by omega, hZero, by omega, by omega⟩
    · right
      exact ⟨by omega, by omega, hOne, by omega, by omega⟩
  · have h := middle_sources 10 q x y (by decide) (by decide) hq hx hy hBack hEmit
    apply Or.inr
    apply Or.inl
    refine ⟨rfl, ?_⟩
    rcases bit_cases x hx with hZero | hOne
    · left
      exact ⟨by omega, by omega, hZero, by omega, by omega⟩
    · right
      exact ⟨by omega, by omega, hOne, by omega, by omega⟩
  · have h := middle_sources 11 q x y (by decide) (by decide) hq hx hy hBack hEmit
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨rfl, ?_⟩
    rcases bit_cases x hx with hZero | hOne
    · left
      exact ⟨by omega, by omega, hZero, by omega, by omega⟩
    · right
      exact ⟨by omega, by omega, hOne, by omega, by omega⟩
  · have h := twelve_sources q x y hq hx hy hBack hEmit
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    refine ⟨rfl, ?_⟩
    rcases h with hNine | hEighteen
    · left
      exact ⟨hNine.1, by omega, hNine.2.1, hNine.2.2.1, by omega, by omega⟩
    · right
      exact ⟨hEighteen.1, by omega, hEighteen.2.1, by omega, by omega⟩
  · have h := thirteen_sources q x y hq hx hy hBack hEmit
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact ⟨rfl, h.1, by omega, h.2.1, h.2.2.1, by omega, by omega⟩

private theorem active_indices (J K L : Nat)
    (hJ : 7 ≤ J) (hKJ : K = J) (hLK : L = K + 1) :
    3 < K ∧ 4 < K ∧ 4 < J ∧ 4 < L := by omega

private theorem selected_thirteen
    (s q u : Nat → Nat) (J K : Nat)
    (h : AncestorFourthResult s q u J K) (hU : u 3 = 13) :
    s 3 = 11 ∧ q 3 = 3 ∧ carry s (J - 4) = 1 := by
  rcases h.2.2.1 with h9 | h12 | h13 | h14 | h9
  · have hf : (9 : Nat) = 13 := h9.2.2.1.symm.trans hU
    cases hf
  · have hf : (12 : Nat) = 13 := h12.2.2.1.symm.trans hU
    cases hf
  · exact ⟨h13.1, h13.2.1, h13.2.2.2⟩
  · have hf : (14 : Nat) = 13 := h14.2.2.1.symm.trans hU
    cases hf
  · have hf : (9 : Nat) = 13 := h9.2.2.1.symm.trans hU
    cases hf

private theorem source_low_one (s z : Nat) (hs : s ≤ 18) (hz : z ≤ 1)
    (hBack : 1 = (s + z) / 10) : (s + 1) / 10 = 1 := by omega

private theorem source_eighteen (q s z : Nat) (hz : z ≤ 1)
    (hFlat : q + 20 = 2 * s + 1 + z)
    (hQ : q = 17 ∨ q = 18) : s = 18 := by omega

theorem physical_ten_eleven_ancestor_fifth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : AncestorFourthResult s q u J K)
    (hU3 : u 3 = 13) (hRange : 9 ≤ u 4 ∧ u 4 ≤ 13) :
    AncestorHistory s q u J K L ∧ AncestorFourthResult s q u J K ∧
    TenElevenAncestorFifth s q u J K := by
  have hSavedHistory := hHistory
  have hSavedPrior := hPrior
  obtain ⟨hS3, hQ3, hSBack4⟩ := selected_thirteen s q u J K hPrior hU3
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hWidthSQ, _hWholeSQ, hQ, hS⟩ := hHistory
  obtain ⟨hQGrow, _hQWidth, _hQ0, _hQ1, _hQ2,
    _hQLow1, _hQLow2, hQLow3, _hQBack1, _hQBack2, _hQBack3⟩ := hQ
  obtain ⟨hSFlat, _hSWidth, _hS0, _hS1, _hS2,
    _hSLow1, _hSLow2, hSLow3, _hSBack1, _hSBack2, _hSBack3⟩ := hS
  obtain ⟨h3K, h4K, h4J, h4L⟩ := active_indices J K L hPrior.1 hKJ hLK
  have hQLow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hQ3, hQLow3]
  have hSLow4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    rw [hS3, hSLow3]
  have hx := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hy := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hz := carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hQBack : carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 4 h4K hq.2.2.2.1).2
  have hSBack : 1 = (s 4 + carry s (J - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSBack4] using
      (folded_carry_transition s J 4 h4J hs.2.2.2.1).2
  have hSLow5 : carry s 5 = 1 := by
    change (s 4 + carry s 4) / 10 = 1
    rw [hSLow4]
    exact source_low_one (s 4) (carry s (J - 5)) (hs.2.2.1 4 h4J) hz hSBack
  have hQLow5 : carry q 5 = q 4 / 10 := by
    change (q 4 + carry q 4) / 10 = q 4 / 10
    rw [hQLow4, Nat.add_zero]
  have hDelay : extended q K (K - 4) = (3 + carry q (K - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ3] using
      folded_delay_update q K 3 h3K hq.2.2.2.1
  have hEmit : u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 := by
    simpa only [hDelay, hQLow4, Nat.add_zero, hMapQ 4 h4L] using
      folded_emission_overflow q K 4 h4K hQGrow
  have hFlat : q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) := by
    have h := next_column_no_overflow s J 4 h4J hs.2.2.2.1 hSFlat
    simpa only [Nat.sub_sub, Nat.reduceAdd, Nat.reduceMul, hSLow5,
      hSBack4, hSLow4, hMapS 4 h4K] using h
  have hCases := scalar_cases (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5)) (carry s (J - 5)) (carry q 5)
    hRange (hq.2.2.1 4 h4K) hx hy hz hQBack hEmit hFlat hQLow5
  exact ⟨hSavedHistory, hSavedPrior, hS3, hQ3, hSLow4, hQLow4,
    hSBack4, hSLow5, hQBack, hFlat, hEmit, hCases,
    source_eighteen (q 4) (s 4) (carry s (J - 5)) hz hFlat⟩

#print axioms physical_ten_eleven_ancestor_fifth
end P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
