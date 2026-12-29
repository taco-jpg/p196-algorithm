import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
SAME Q/S column6 ancestors of the retained G9/U3=13/G4=4 branch.
The accepted growing balance is applied with A=4 and the actual
difference U6-4. No growing inverse or predecessor is reconstructed. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineThirteenFourSeventhAncestorRows (u q s z e : Nat) : Prop :=
  (u = 5 ∧ q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (u = 5 ∧ q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1) ∨
  (u = 6 ∧ q = 2 ∧ s = 10 ∧ z = 0 ∧ e = 1) ∨
  (u = 6 ∧ q = 11 ∧ s = 15 ∧ z = 1 ∧ e = 0) ∨
  (u = 7 ∧ q = 3 ∧ s = 11 ∧ z = 0 ∧ e = 0) ∨
  (u = 7 ∧ q = 12 ∧ s = 15 ∧ z = 1 ∧ e = 1)

def NineThirteenFourSeventhAncestorResult
    (s q u : Nat → Nat) (J K : Nat) : Prop :=
  carry q 7 = carry q (K - 6) ∧ carry s 7 = 1 ∧
  NineThirteenFourSeventhAncestorRows (u 6) (q 6) (s 6)
    (carry q (K - 6)) (carry s (J - 7))

theorem seventh_ancestor_rows
    (u q s z e : Nat)
    (hz : z ≤ 1) (he : e ≤ 1) (hs : s ≤ 18)
    (hu : u = 5 ∨ u = 6 ∨ u = 7)
    (hQ : q = (u - 4) + 9 * z)
    (hReverse : 1 = (s + e) / 10)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    10 ≤ s ∧ s ≤ 15 ∧ NineThirteenFourSeventhAncestorRows u q s z e := by
  have hz01 : z = 0 ∨ z = 1 := by omega
  have he01 : e = 0 ∨ e = 1 := by omega
  unfold NineThirteenFourSeventhAncestorRows
  rcases hu with rfl | rfl | rfl <;>
    rcases hz01 with rfl | rfl <;>
    rcases he01 with rfl | rfl <;>
    simp only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at hQ <;>
    subst q <;> omega

theorem physical_nine_thirteen_four_seventh_ancestors
    (s q u : Nat → Nat) (J K : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hJ : 7 ≤ J) (hK : 7 ≤ K)
    (hFlat : carry s J = 0) (hGrow : carry q K = 1)
    (hMapS6 : nextColumns s J 6 = q 6)
    (hMapQ6 : nextColumns q K 6 = u 6)
    (hS5 : s 5 = 11) (hQ5 : q 5 = 4)
    (hSBack6 : carry s (J - 6) = 1)
    (hU6 : u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) :
    NineThirteenFourSeventhAncestorResult s q u J K := by
  have h5J : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 7) hJ
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 7) hK
  have h6J : 6 < J := Nat.lt_of_lt_of_le (by decide : 6 < 7) hJ
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have hSLow5 := carry_bounded s J hs.2.2.1 5 h5J
  have hQLow5 := carry_bounded q K hq.2.2.1 5 (Nat.le_of_lt h5K)
  have hSLow6 : carry s 6 = 1 := by
    change (s 5 + carry s 5) / 10 = 1
    rw [hS5]
    omega
  have hQLow6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    rw [hQ5]
    omega
  have hQBit6 := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hQBit7 := carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7)
  have hSBit7 := carry_bounded s J hs.2.2.1 (J - 7) (Nat.sub_le J 7)
  have hQBack6 : carry q (K - 6) = (q 6 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hDelayQ5 : extended q K (K - 6) =
      (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hEmitQ6 : u 6 = q 6 % 10 + (4 + carry q (K - 6)) % 10 := by
    simpa only [hQLow6, hDelayQ5, hQ5, Nat.add_zero] using
      hMapQ6.symm.trans (folded_emission_overflow q K 6 h6K hGrow)
  have hDifference : 1 ≤ u 6 - 4 ∧ u 6 - 4 ≤ 8 ∧ 4 + (u 6 - 4) = u 6 := by
    rcases hU6 with h | h | h <;> rw [h] <;> decide
  have hPrevious : SevenColumn.carry (4 + 9 * 0) (carry q (K - 6)) = 0 := by
    change (4 + carry q (K - 6)) / 10 = 0
    omega
  have hEmitBalance : 4 + (u 6 - 4) =
      SevenColumn.lowDigit (q 6) 0 +
      SevenColumn.lowDigit (4 + 9 * 0) (carry q (K - 6)) := by
    simpa only [SevenColumn.lowDigit, Nat.mul_zero, Nat.add_zero,
      hDifference.2.2] using hEmitQ6
  have hReverse : SevenColumn.carry (q 6) (carry q (K - 7)) =
      carry q (K - 6) := hQBack6.symm
  have hBalanced :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      4 (u 6 - 4) 0 (q 6) (carry q (K - 6)) (carry q (K - 7))
      hDifference.1 hDifference.2.1 (by decide)
      (Nat.lt_succ_of_le (hq.2.2.1 6 h6K))
      (Nat.lt_succ_of_le hQBit6) (Nat.lt_succ_of_le hQBit7)
      hPrevious hEmitBalance hReverse
  have hQLow7 : carry q 7 = carry q (K - 6) := by
    change (q 6 + carry q 6) / 10 = carry q (K - 6)
    rw [hQLow6]
    exact hBalanced.2
  have hSReverse : 1 = (s 6 + carry s (J - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSBack6] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).2
  have hEmitS6 : q 6 = (s 6 + 1) % 10 + (s 6 + carry s (J - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow6] using
      hMapS6.symm.trans
        (folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hFlat)
  have hRows := seventh_ancestor_rows
    (u 6) (q 6) (s 6) (carry q (K - 6)) (carry s (J - 7))
    hQBit6 hSBit7 (hs.2.2.1 6 h6J) hU6 hBalanced.1 hSReverse hEmitS6
  have hSLow7 : carry s 7 = 1 := by
    change (s 6 + carry s 6) / 10 = 1
    rw [hSLow6]
    have hLower := hRows.1
    have hUpper := hRows.2.1
    omega
  exact ⟨hQLow7, hSLow7, hRows.2.2⟩

#print axioms seventh_ancestor_rows
#print axioms physical_nine_thirteen_four_seventh_ancestors
end P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventhAncestors
