import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The SAME S3=12, S->Q->U history forces Q4>=1 and U4>=5.
The complete supplied history and fourth-profile contracts remain intact.
No extra actual-row premise, fresh ancestor, or fifth-coordinate bound. -/
namespace P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem zero_back_output_core
    (a d z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : d + 10 * ((a + 1) / 10) = 2 * a + 1 + z) :
    1 ≤ d ∧ d ≤ 18 := by
  have ha : a ≤ 9 := by omega
  by_cases ha9 : a = 9
  · have hz0 : z = 0 := by omega
    rw [ha9, hz0] at hEmit
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hEmit
    omega
  · have hQuot : (a + 1) / 10 = 0 := by omega
    rw [hQuot] at hEmit
    omega

theorem zero_back_low_one_output
    (a d z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : d + 10 * ((a + 1) / 10) = 2 * a + 1 + z) :
    1 ≤ d ∧ d ≤ 18 := by
  exact zero_back_output_core a d z hz hBack hEmit

private theorem back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem back_five (K : Nat) : K - 1 - 4 = K - 5 := by omega

private theorem positive_digit_plus_back
    (a b c : Nat) (ha : 1 ≤ a) (hb : b ≤ 1)
    (hBack : b = (a + c) / 10) :
    5 ≤ a % 10 + 4 + b := by
  by_cases hSmall : a < 10
  · rw [Nat.mod_eq_of_lt hSmall]
    omega
  · have hb1 : b = 1 := by omega
    rw [hb1]
    omega

private theorem growing_fourth_five_core
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1)
    (hThird : q 3 = 4) (hPositive : 1 ≤ q 4) :
    5 ≤ nextColumns q K 4 := by
  have h3 : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 5) hK
  have h4 : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK
  have hLow3 := carry_bounded q K hq.2.2.1 3 (Nat.le_of_lt h3)
  have hLow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hThird]
    omega
  have hBit := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hBack : carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 := by
    simpa only [back_five] using
      (folded_carry_transition q K 4 h4 hq.2.2.2.1).2
  have hDelay : extended q K (K - 4) = (4 + carry q (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, back_four, hThird] using
      folded_delay_update q K 3 h3 hq.2.2.2.1
  have hSmall : 4 + carry q (K - 4) < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at hDelay
  have hEmit := folded_emission_overflow q K 4 h4 hGrow
  rw [hLow4, Nat.add_zero, hDelay] at hEmit
  have hLower := positive_digit_plus_back
    (q 4) (carry q (K - 4)) (carry q (K - 5)) hPositive hBit hBack
  omega

theorem growing_fourth_lower_five
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1)
    (hThird : q 3 = 4) (hPositive : 1 ≤ q 4) :
    5 ≤ nextColumns q K 4 := by
  exact growing_fourth_five_core q K hq hK hGrow hThird hPositive

private theorem selected_twelve
    (s q u : Nat → Nat) (J K : Nat)
    (hAncestor : AncestorFourthResult s q u J K) (hTwelve : s 3 = 12) :
    q 3 = 4 ∧ carry s (J - 4) = 0 := by
  rcases hAncestor.2.2.1 with h9 | h11a | h11b | h12 | h14
  · have hBad := h9.1
    omega
  · have hBad := h11a.1
    omega
  · have hBad := h11b.1
    omega
  · exact ⟨h12.2.1, h12.2.2.2⟩
  · have hBad := h14.1
    omega

private theorem twelve_low_one (b : Nat) (hb : b ≤ 1) :
    (12 + b) / 10 = 1 := by omega

theorem physical_twelve_fourth_lower_five
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : AncestorFourthResult s q u J K)
    (hTwelve : s 3 = 12) :
    AncestorHistory s q u J K L ∧
    AncestorFourthResult s q u J K ∧
    1 ≤ q 4 ∧ 5 ≤ u 4 := by
  have hOriginalHistory := hHistory
  obtain ⟨hQ3, hBackS4⟩ := selected_twelve s q u J K hAncestor hTwelve
  obtain ⟨_, _, hLK, hKJ, hMapQ, hMapS, _, _, hQ, hS⟩ := hHistory
  have hJ5 : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 7) hAncestor.1
  have hK5 : 5 ≤ K := by
    rw [hKJ]
    exact hJ5
  have h3J : 3 < J := Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ5
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ5
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK5
  have hLowS3 := carry_bounded s J hs.2.2.1 3 (Nat.le_of_lt h3J)
  have hLowS4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    rw [hTwelve]
    exact twelve_low_one (carry s 3) hLowS3
  have hFold := folded_carry_transition s J 4 h4J hs.2.2.2.1
  have hBack : 0 = (s 4 + carry s (J - 5)) / 10 := by
    simpa only [back_five, hBackS4] using hFold.2
  have hEmit : q 4 + 10 * ((s 4 + 1) / 10) =
      2 * s 4 + 1 + carry s (J - 5) := by
    have h := next_column_no_overflow s J 4 h4J hs.2.2.2.1 hS.1
    rw [hFold.1, hLowS4, hBackS4] at h
    simpa only [Nat.add_zero, back_five, hMapS 4 h4K] using h
  have hBit := carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hPositive : 1 ≤ q 4 :=
    (zero_back_low_one_output (s 4) (q 4) (carry s (J - 5)) hBit hBack hEmit).1
  have hLowerRaw := growing_fourth_lower_five q K hq hK5 hQ.1 hQ3 hPositive
  have h4L : 4 < L := by
    rw [hLK]
    exact Nat.lt_trans h4K (Nat.lt_succ_self K)
  have hLower : 5 ≤ u 4 := by
    simpa only [hMapQ 4 h4L] using hLowerRaw
  exact ⟨hOriginalHistory, hAncestor, hPositive, hLower⟩

#print axioms zero_back_low_one_output
#print axioms growing_fourth_lower_five
#print axioms physical_twelve_fourth_lower_five
end P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
