import Lean
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
Extend the SAME U3=13 ancestor ports to the disjoint U4=7/8 branch.
The existing private profile/width helpers and public growing_source_balance
are reused without editing their provider or repeating its inverse proofs. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedNineThirteenAncestor[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def NineThirteenAncestorCases (a q s x z low : Nat) : Prop :=
  (a = 7 ∧ q = 4 ∧ s = 11 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
  (a = 7 ∧ q = 13 ∧ s = 16 ∧ x = 1 ∧ z = 0 ∧ low = 1) ∨
  (a = 8 ∧ q = 5 ∧ s = 12 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
  (a = 8 ∧ q = 14 ∧ s = 16 ∧ x = 1 ∧ z = 1 ∧ low = 1)

def NineThirteenAncestorFifth (s q u : Nat → Nat) (J K : Nat) : Prop :=
  s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  NineThirteenAncestorCases (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry s (J - 5)) (carry q 5)

/-- The low-output cases reuse the existing generic interior inverse.
The actual next reverse-Q bit remains in the original quotient premise. -/
theorem seven_eight_ancestor_cases
    (a q s x y z low : Nat)
    (hRange : a = 7 ∨ a = 8)
    (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBack : x = (q + y) / 10)
    (hEmit : a = q % 10 + (3 + x) % 10)
    (hFlat : q + 20 = 2 * s + 1 + z)
    (hLow : low = q / 10) :
    NineThirteenAncestorCases a q s x z low := by
  have hB : 1 ≤ a - 3 := by
    rcases hRange with hSeven | hEight <;> omega
  have hB8 : a - 3 ≤ 8 := by
    rcases hRange with hSeven | hEight <;> omega
  have hA : 3 + (a - 3) = a := by
    rcases hRange with hSeven | hEight <;> omega
  have hPrev : SevenColumn.carry (3 + 9 * 0) x = 0 := by
    change (3 + x) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have hValue : 3 + (a - 3) =
      SevenColumn.lowDigit q 0 + SevenColumn.lowDigit (3 + 9 * 0) x := by
    simpa only [hA, SevenColumn.lowDigit, Nat.mul_zero, Nat.add_zero] using hEmit
  have hReverse : SevenColumn.carry q y = x := hBack.symm
  have hSource :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      3 (a - 3) 0 q x y hB hB8 (by decide)
      (Nat.lt_succ_of_le hq)
      (Nat.lt_of_le_of_lt hx (by decide : 1 < 2))
      (Nat.lt_of_le_of_lt hy (by decide : 1 < 2)) hPrev hValue hReverse
  have hQ : q = (a - 3) + 9 * x := hSource.1
  have hQuot : q / 10 = x := by
    simpa only [SevenColumn.carry, Nat.add_zero] using hSource.2
  have hLowX : low = x := hLow.trans hQuot
  unfold NineThirteenAncestorCases
  rcases hRange with hSeven | hEight
  · subst a
    rcases savedNineThirteenAncestor[bit_cases] x hx with hZero | hOne
    · subst x
      apply Or.inl
      exact ⟨rfl, by omega, by omega, rfl, by omega, hLowX⟩
    · subst x
      apply Or.inr
      apply Or.inl
      exact ⟨rfl, by omega, by omega, rfl, by omega, hLowX⟩
  · subst a
    rcases savedNineThirteenAncestor[bit_cases] x hx with hZero | hOne
    · subst x
      apply Or.inr
      apply Or.inr
      apply Or.inl
      exact ⟨rfl, by omega, by omega, rfl, by omega, hLowX⟩
    · subst x
      apply Or.inr
      apply Or.inr
      apply Or.inr
      exact ⟨rfl, by omega, by omega, rfl, by omega, hLowX⟩

/-- Keep the complete SAME two-parent history and original fourth profile.
All widths and the common U3=13 ports come from existing supplier helpers. -/
theorem physical_nine_thirteen_ancestor_fifth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : AncestorFourthResult s q u J K)
    (hU3 : u 3 = 13) (hRange : u 4 = 7 ∨ u 4 = 8) :
    AncestorHistory s q u J K L ∧ AncestorFourthResult s q u J K ∧
    NineThirteenAncestorFifth s q u J K := by
  have hSavedHistory := hHistory
  have hSavedPrior := hPrior
  obtain ⟨hS3, hQ3, hSBack4⟩ :=
    savedNineThirteenAncestor[selected_thirteen] s q u J K hPrior hU3
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hWidthSQ, _hWholeSQ, hQ, hS⟩ := hHistory
  obtain ⟨hQGrow, _hQWidth, _hQ0, _hQ1, _hQ2,
    _hQLow1, _hQLow2, hQLow3, _hQBack1, _hQBack2, _hQBack3⟩ := hQ
  obtain ⟨hSFlat, _hSWidth, _hS0, _hS1, _hS2,
    _hSLow1, _hSLow2, hSLow3, _hSBack1, _hSBack2, _hSBack3⟩ := hS
  obtain ⟨h3K, h4K, h4J, h4L⟩ :=
    savedNineThirteenAncestor[active_indices] J K L hPrior.1 hKJ hLK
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
    exact savedNineThirteenAncestor[source_low_one]
      (s 4) (carry s (J - 5)) (hs.2.2.1 4 h4J) hz hSBack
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
  have hCases := seven_eight_ancestor_cases (u 4) (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5)) (carry s (J - 5)) (carry q 5)
    hRange (hq.2.2.1 4 h4K) hx hy hz hQBack hEmit hFlat hQLow5
  exact ⟨hSavedHistory, hSavedPrior, hS3, hQ3, hSLow4, hQLow4,
    hSBack4, hSLow5, hQBack, hFlat, hEmit, hCases⟩

private theorem matched_widths
    (q u : Nat → Nat) (K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K) (hLK : L = K + 1)
    (hQ3 : q 3 = 3) (hU3 : u 3 = 13)
    (hU4 : u 4 = 7 ∨ u 4 = 8) (hQ4 : 4 ≤ q 4) :
    9 ≤ K ∧ 10 ≤ L := by
  have hL8 : 8 ≤ L := by omega
  have hL10 : 10 ≤ L := by
    by_cases hTen : 10 ≤ L
    · exact hTen
    have hCases : L = 8 ∨ L = 9 := by omega
    rcases hCases with hEight | hNine
    · subst L
      have hSym := hu.2.2.2.1 3 (by decide : 3 < 8)
      change u 3 = u 4 at hSym
      have hFour : u 4 = 13 := hSym.symm.trans hU3
      rcases hU4 with hSeven | hEight <;> omega
    · subst L
      have hK8 : K = 8 := by omega
      subst K
      have hSym := hq.2.2.2.1 3 (by decide : 3 < 8)
      change q 3 = q 4 at hSym
      have hFour : q 4 = 3 := hSym.symm.trans hQ3
      omega
  exact ⟨by omega, hL10⟩

/-- The matched ports exclude both short widths on the SAME original rows.
The whole previous physical conclusion remains the first conjunct. -/
theorem physical_nine_thirteen_ancestor_widths
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hu : Admissible L u)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : AncestorFourthResult s q u J K)
    (hU3 : u 3 = 13) (hRange : u 4 = 7 ∨ u 4 = 8) :
    (AncestorHistory s q u J K L ∧ AncestorFourthResult s q u J K ∧
      NineThirteenAncestorFifth s q u J K) ∧
    9 ≤ J ∧ 9 ≤ K ∧ 10 ≤ L := by
  have hOld := physical_nine_thirteen_ancestor_fifth
    s q u J K L hs hq hHistory hPrior hU3 hRange
  have hLK : L = K + 1 := hHistory.2.2.1
  have hKJ : K = J := hHistory.2.2.2.1
  have hK7 : 7 ≤ K := by
    rw [hKJ]
    exact hPrior.1
  obtain ⟨_hS3, hQ3, _hSLow4, _hQLow4, _hSBack4, _hSLow5,
    _hQBack, _hFlat, _hEmit, hCases⟩ := hOld.2.2
  have hQ4 : 4 ≤ q 4 := by
    rcases hCases with hFirst | hSecond | hThird | hFourth
    · have hValue := hFirst.2.1
      omega
    · have hValue := hSecond.2.1
      omega
    · have hValue := hThird.2.1
      omega
    · have hValue := hFourth.2.1
      omega
  have hWidths := matched_widths q u K L hq hu hK7 hLK hQ3 hU3 hRange hQ4
  exact ⟨hOld, by simpa only [hKJ] using hWidths.1, hWidths.1, hWidths.2⟩


#print axioms seven_eight_ancestor_cases
#print axioms physical_nine_thirteen_ancestor_fifth
#print axioms physical_nine_thirteen_ancestor_widths
end P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
