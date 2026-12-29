import Lean
import P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
import P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

/-! SOURCE_ONLY_UNCOMPILED.
On the SAME B -> S -> Q -> U ancestry, U3=12 forces U4>=10 and reverse U4=1.
The accepted private eleven inverses are reused; the growing Q delay keeps
the actual reverse Q4 bit. No terminal D4 premise or nine-tail clock is added. -/
namespace P196.Direct196Nongrowth.Earlier000TwelveFourthReverseOne
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedTwelveEleven[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000FiveSevenFourElevenEighteenTwoObstruction
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

theorem growing_eleven_fourth_ge_eight
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hS3 : nextColumns b H 3 = 11) :
    8 ≤ nextColumns b H 4 := by
  have h2 : 2 < H := Nat.lt_of_lt_of_le (by decide : 2 < 6) hH
  have h3 : 3 < H := Nat.lt_of_lt_of_le (by decide : 3 < 6) hH
  have h4 : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 6) hH
  have hBound3 := carry_bounded b H hb.2.2.1 (H - 3) (Nat.sub_le H 3)
  have hBound4 := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBack3 : carry b (H - 3) = (b 3 + carry b (H - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 3 h3 hb.2.2.2.1).2
  have hDelay3 : extended b H (H - 3) = (b 2 + carry b (H - 3)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 2 h2 hb.2.2.2.1
  have hEmit3 : 11 = (b 3 + carry b 3) % 10 +
      (b 2 + carry b (H - 3)) % 10 := by
    simpa only [hDelay3] using
      hS3.symm.trans (folded_emission_overflow b H 3 h3 hPrior.1)
  have hFourth :
      (b 3 = 9 ∧ carry b 4 = 0 ∧ carry b (H - 4) = 0) ∨
      (b 3 = 18 ∧ carry b 4 = 1) := by
    rcases hPrior.2.2.2.2.2.1 with ⟨hB2, hLow3, _⟩ | ⟨hB2, hLow3, _⟩
    · have hStep := savedTwelveEleven[eleven_after_two]
        (b 3) (carry b (H - 3)) (carry b (H - 4))
        (hb.2.2.1 3 h3) hBound3 hBound4 hBack3
        (by simpa only [hB2, hLow3, Nat.add_zero] using hEmit3)
      rcases hStep with ⟨hB3, hBack4⟩ | hB3
      · left
        refine ⟨hB3, ?_, hBack4⟩
        change (b 3 + carry b 3) / 10 = 0
        simp only [hB3, hLow3]
      · right
        refine ⟨hB3, ?_⟩
        change (b 3 + carry b 3) / 10 = 1
        simp only [hB3, hLow3]
    · have hB3 := savedTwelveEleven[eleven_after_eleven]
        (b 3) (carry b (H - 3)) (carry b (H - 4))
        (hb.2.2.1 3 h3) hBound3 hBound4 hBack3
        (by simpa only [hB2, hLow3] using hEmit3)
      right
      refine ⟨hB3, ?_⟩
      change (b 3 + carry b 3) / 10 = 1
      simp only [hB3, hLow3]
  have hDelay4 : extended b H (H - 4) = (b 3 + carry b (H - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 3 h3 hb.2.2.2.1
  have hEmit4 : nextColumns b H 4 = (b 4 + carry b 4) % 10 +
      (b 3 + carry b (H - 4)) % 10 := by
    simpa only [hDelay4] using
      folded_emission_overflow b H 4 h4 hPrior.1
  rcases hFourth with ⟨hB3, hLow4, hBack4⟩ | ⟨hB3, hLow4⟩
  · simp only [hB3, hLow4, hBack4, Nat.add_zero, Nat.reduceMod] at hEmit4
    omega
  · have hDelay : (18 + carry b (H - 4)) % 10 = 8 + carry b (H - 4) := by
      omega
    rw [hB3, hLow4, hDelay] at hEmit4
    omega

theorem eight_nine_two_growing_lower
    (a q u x y z : Nat) (ha : 8 ≤ a)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBackS : 0 = (a + x) / 10)
    (hSQ : q = (a + 1) % 10 + (a + x) % 10)
    (hBackQ : y = (q + z) / 10)
    (hQU : u = q % 10 + (2 + y) % 10) :
    10 ≤ u := by
  have hUpper : a ≤ 9 := by omega
  have hCases : a = 8 ∨ a = 9 := by omega
  rcases hCases with rfl | rfl
  · have hMod : (8 + x) % 10 = 8 + x := by omega
    rw [hMod] at hSQ
    simp only [Nat.reduceAdd, Nat.reduceMod] at hSQ
    have hY : y = 1 := by omega
    have hQMod : q % 10 = q - 10 := by omega
    rw [hY, hQMod] at hQU
    simp only [Nat.reduceAdd, Nat.reduceMod] at hQU
    omega
  · have hX : x = 0 := by omega
    rw [hX] at hSQ
    simp only [Nat.reduceAdd, Nat.reduceMod] at hSQ
    have hDelay : (2 + y) % 10 = 2 + y := by omega
    rw [hSQ, hDelay] at hQU
    simp only [Nat.reduceMod] at hQU
    omega

private theorem high_carry_one (a x : Nat)
    (ha : 10 ≤ a) (hA : a ≤ 18) (hx : x ≤ 1) :
    (a + x) / 10 = 1 := by omega

theorem physical_twelve_fourth_reverse_one
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 6 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hMapB : ∀ i, i < J → nextColumns b H i = s i)
    (hHistory : AncestorHistory s q u J K L)
    (hProfile : AncestorFourthResult s q u J K)
    (hU3 : u 3 = 12) :
    10 ≤ u 4 ∧ carry u (L - 4) = 1 := by
  have hBranch : s 3 = 11 ∧ q 3 = 2 ∧ carry s (J - 4) = 0 := by
    rcases hProfile.2.2.1 with h9 | h12 | h13 | h14 | hLast
    · exact False.elim ((by decide : (12 : Nat) ≠ 9) (hU3.symm.trans h9.2.2.1))
    · exact ⟨h12.1, h12.2.1, h12.2.2.2⟩
    · exact False.elim ((by decide : (12 : Nat) ≠ 13) (hU3.symm.trans h13.2.2.1))
    · exact False.elim ((by decide : (12 : Nat) ≠ 14) (hU3.symm.trans h14.2.2.1))
    · exact False.elim ((by decide : (12 : Nat) ≠ 9) (hU3.symm.trans hLast.2.2.1))
  obtain ⟨hS3, hQ3, hSBack4⟩ := hBranch
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS, _hIterWidth,
    _hIterMap, hQPorts, hSPorts⟩ := hHistory
  have h3J : 3 < J := Nat.lt_of_lt_of_le (by decide : 3 < 7) hProfile.1
  have h4J : 4 < J := Nat.lt_of_lt_of_le (by decide : 4 < 7) hProfile.1
  have h4K : 4 < K := hKJ.symm ▸ h4J
  have h3K : 3 < K := Nat.lt_trans (by decide : 3 < 4) h4K
  have h4L : 4 < L := by
    simpa only [hLK] using Nat.lt_of_lt_of_le h4K (Nat.le_succ K)
  have hS4Lower : 8 ≤ s 4 := by
    have hRaw := growing_eleven_fourth_ge_eight b H hb hH hPrior
      ((hMapB 3 h3J).trans hS3)
    simpa only [hMapB 4 h4J] using hRaw
  have hSLow3 : carry s 3 = 0 := hSPorts.2.2.2.2.2.2.2.1
  have hQLow3 : carry q 3 = 1 := hQPorts.2.2.2.2.2.2.2.1
  have hSLow4 : carry s 4 = 1 := by
    change (s 3 + carry s 3) / 10 = 1
    simp only [hS3, hSLow3, Nat.reduceAdd, Nat.reduceDiv]
  have hQLow4 : carry q 4 = 0 := by
    change (q 3 + carry q 3) / 10 = 0
    simp only [hQ3, hQLow3, Nat.reduceAdd, Nat.reduceDiv]
  have hSReverse : 0 = (s 4 + carry s (J - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSBack4] using
      (folded_carry_transition s J 4 h4J hs.2.2.2.1).2
  have hSQ : q 4 = (s 4 + 1) % 10 + (s 4 + carry s (J - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow4] using
      (hMapS 4 h4K).symm.trans
        (folded_emission_no_overflow s J 4 h4J hs.2.2.2.1 hSPorts.1)
  have hQReverse : carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 4 h4K hq.2.2.2.1).2
  have hDelayQ4 : extended q K (K - 4) = (2 + carry q (K - 4)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ3] using
      folded_delay_update q K 3 h3K hq.2.2.2.1
  have hQU : u 4 = q 4 % 10 + (2 + carry q (K - 4)) % 10 := by
    simpa only [hQLow4, Nat.add_zero, hDelayQ4] using
      (hMapQ 4 h4L).symm.trans (folded_emission_overflow q K 4 h4K hQPorts.1)
  have hLower := eight_nine_two_growing_lower (s 4) (q 4) (u 4)
    (carry s (J - 5)) (carry q (K - 4)) (carry q (K - 5)) hS4Lower
    (carry_bounded s J hs.2.2.1 (J - 5) (Nat.sub_le J 5))
    (carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4))
    (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
    hSReverse hSQ hQReverse hQU
  have hUReverse : carry u (L - 4) = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition u L 4 h4L hu.2.2.2.1).2
  refine ⟨hLower, hUReverse.trans ?_⟩
  exact high_carry_one (u 4) (carry u (L - 5)) hLower (hu.2.2.1 4 h4L)
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))

#print axioms growing_eleven_fourth_ge_eight
#print axioms eight_nine_two_growing_lower
#print axioms physical_twelve_fourth_reverse_one
end P196.Direct196Nongrowth.Earlier000TwelveFourthReverseOne
