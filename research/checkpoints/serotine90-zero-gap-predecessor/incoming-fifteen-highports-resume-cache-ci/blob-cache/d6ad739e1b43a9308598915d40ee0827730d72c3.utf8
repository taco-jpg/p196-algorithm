import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
import P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Retain the complete SAME S->Q->U history and fourth result.
The six matched fifth profiles use the actual two reverse carry indices.
A separate growing-nine lemma recovers the SAME incoming B4 from S4. -/
namespace P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem back_four (K : Nat) : K - 1 - 3 = K - 4 := by omega
private theorem back_five (K : Nat) : K - 1 - 4 = K - 5 := by omega
private theorem twelve_low_one (b : Nat) (hb : b ≤ 1) :
    (12 + b) / 10 = 1 := by omega
private theorem four_low_zero (b : Nat) (hb : b ≤ 1) :
    (4 + b) / 10 = 0 := by omega
private theorem four_plus_bit_lt (b : Nat) (hb : b ≤ 1) :
    4 + b < 10 := by omega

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


private theorem high_back_small_digit_reconstruct
    (a s z : Nat) (ha : a ≤ 18) (hz : z ≤ 1)
    (hBack : 1 = (a + z) / 10) (hDigit : s = a % 10) (hs : s ≤ 6) :
    a = s + 10 := by
  have hLower : 9 ≤ a := by omega
  have hNotNine : a ≠ 9 := by
    intro h9
    rw [h9] at hDigit
    simp only [Nat.reduceMod] at hDigit
    omega
  have hTen : 10 ≤ a := by omega
  omega

theorem physical_twelve_fifth_six_profiles
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : AncestorFourthResult s q u J K)
    (hTwelve : s 3 = 12)
    (hRange : u 4 = 5 ∨ u 4 = 6 ∨ u 4 = 9) :
    AncestorHistory s q u J K L ∧
    AncestorFourthResult s q u J K ∧
    (u 4 = 5 ∨ u 4 = 6 ∨ u 4 = 9) ∧
    TwelveFifthProfiles (s 4) (q 4) (u 4)
      (carry s (J - 5)) (carry q (K - 4)) ∧ s 4 ≤ 6 := by
  have hOriginalHistory := hHistory
  obtain ⟨hQ3, hBackS4⟩ := selected_twelve s q u J K hAncestor hTwelve
  obtain ⟨_, _, hLK, hKJ, hMapQ, hMapS, _, _, hQ, hS⟩ := hHistory
  have hJ5 : 5 ≤ J := Nat.le_trans (by decide : 5 ≤ 7) hAncestor.1
  have hK5 : 5 ≤ K := by
    rw [hKJ]
    exact hJ5
  have h3J : 3 < J := Nat.lt_of_lt_of_le (by decide : 3 < 5) hJ5
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 5) hJ5
  have h3K : 3 < K := Nat.lt_of_lt_of_le (by decide : 3 < 5) hK5
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 5) hK5
  have h4L : 4 < L := by
    rw [hLK]
    exact Nat.lt_trans h4K (Nat.lt_succ_self K)
  have hLowS3 := carry_bounded s J hs.2.2.1 3 (Nat.le_of_lt h3J)
  have hLowQ3 := carry_bounded q K hq.2.2.1 3 (Nat.le_of_lt h3K)
  have hLowS4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    rw [hTwelve]
    exact twelve_low_one (carry s 3) hLowS3
  have hLowQ4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    rw [hQ3]
    exact four_low_zero (carry q 3) hLowQ3
  have hFoldS := folded_carry_transition s J 4 h4J hs.2.2.2.1
  have hFoldQ := folded_carry_transition q K 4 h4K hq.2.2.2.1
  have hBackS : 0 = (s 4 + carry s (J - 5)) / 10 := by
    simpa only [back_five, hBackS4] using hFoldS.2
  have hBackQ : carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 := by
    simpa only [back_five] using hFoldQ.2
  have hSQ : q 4 + 10 * ((s 4 + 1) / 10) =
      2 * s 4 + 1 + carry s (J - 5) := by
    have h := next_column_no_overflow s J 4 h4J hs.2.2.2.1 hS.1
    rw [hFoldS.1, hLowS4, hBackS4] at h
    simpa only [Nat.add_zero, back_five, hMapS 4 h4K] using h
  have hx := carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5)
  have hy := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hz := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hDelay : extended q K (K - 4) = (4 + carry q (K - 4)) % 10 := by
    simpa only [Nat.reduceAdd, back_four, hQ3] using
      folded_delay_update q K 3 h3K hq.2.2.2.1
  rw [Nat.mod_eq_of_lt (four_plus_bit_lt (carry q (K - 4)) hy)] at hDelay
  have hQU : u 4 = q 4 % 10 + 4 + carry q (K - 4) := by
    have h := folded_emission_overflow q K 4 h4K hQ.1
    rw [hLowQ4, Nat.add_zero, hDelay] at h
    simpa only [hMapQ 4 h4L, Nat.add_assoc] using h
  have hResult := twelve_fifth_six_profiles
    (s 4) (q 4) (u 4)
    (carry s (J - 5)) (carry q (K - 4)) (carry q (K - 5))
    (hq.2.2.1 4 h4K) hx hy hz hBackS hBackQ hSQ hQU hRange
  exact ⟨hOriginalHistory, hAncestor, hRange, hResult⟩

theorem growing_nine_fifth_reconstruct
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b)
    (hH : 5 ≤ H) (hGrow : carry b H = 1)
    (hThird : b 3 = 9) (hLow : carry b 4 = 0)
    (hBack : carry b (H - 4) = 1)
    (hSmall : nextColumns b H 4 ≤ 6) :
    b 4 = nextColumns b H 4 + 10 := by
  have h3 : 3 < H := Nat.lt_of_lt_of_le (by decide : 3 < 5) hH
  have h4 : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 5) hH
  have hDelay : extended b H (H - 4) = 0 := by
    simpa only [Nat.reduceAdd, back_four, hThird, hBack, Nat.reduceMod] using
      folded_delay_update b H 3 h3 hb.2.2.2.1
  have hDigit : nextColumns b H 4 = b 4 % 10 := by
    simpa only [hLow, Nat.add_zero, hDelay] using
      folded_emission_overflow b H 4 h4 hGrow
  have hReverse : 1 = (b 4 + carry b (H - 5)) / 10 := by
    simpa only [back_five, hBack] using
      (folded_carry_transition b H 4 h4 hb.2.2.2.1).2
  have hBit := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  exact high_back_small_digit_reconstruct
    (b 4) (nextColumns b H 4) (carry b (H - 5))
    (hb.2.2.1 4 h4) hBit hReverse hDigit hSmall

#print axioms physical_twelve_fifth_six_profiles
#print axioms growing_nine_fifth_reconstruct
end P196.Direct196Nongrowth.Earlier000TwelveFifthSixPhysical
