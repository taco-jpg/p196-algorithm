import Lean
import P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME original U3=13,G3=9,G4=4,G5=9 branch fixes two upstream
columns. Its existing matched S/Q/U history then selects two correlated
sixth ancestors. The actual reverse-Q5 bit remains in every growing
balance. The generic A4/B4 inverse is reused directly. -/
namespace P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open P196.Direct196Nongrowth.Earlier000NeutralFlatExitStates
open P196.Direct196Nongrowth.Earlier000NineFollowingFourth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineThirteenAncestorFifth
open P196.Direct196Nongrowth.Earlier000NineThirteenSevenSixth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "savedNineFourExit[" n:ident "]" : term => do
  let supplier := `P196.Direct196Nongrowth.Earlier000NineFollowingFourth
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def NineThirteenFourUpstream (u : Nat → Nat) (L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 7 ∧ u 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry u 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry u (L - 5) = 0 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0

def NineThirteenFourAncestorSixth (s q u : Nat → Nat) (J K : Nat) : Prop :=
  u 4 = 7 ∧ u 5 = 8 ∧
  q 5 = 4 + 9 * carry q (K - 5) ∧ carry q 6 = carry q (K - 5) ∧
  ((q 4 = 4 ∧ s 4 = 11 ∧ q 5 = 4 ∧ s 5 = 11 ∧
    carry q (K - 5) = 0 ∧ carry q 6 = 0 ∧ carry s (J - 6) = 1) ∨
   (q 4 = 13 ∧ s 4 = 16 ∧ q 5 = 13 ∧ s 5 = 6 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ carry s (J - 6) = 0))

private theorem seven_eight_four_profile
    (a b c x y z : Nat) (ha : a = 7 ∨ a = 8)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : 4 = (c + 1) % 10 + (c + z) % 10) :
    a = 7 ∧ b = 15 ∧ c = 11 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  have ha7 : 7 ≤ a := by rcases ha with rfl | rfl <;> decide
  have ha8 : a ≤ 8 := by rcases ha with rfl | rfl <;> decide
  have hAM1 : (a + 1) % 10 = a + 1 := by omega
  have hAM2 : (a + x) % 10 = a + x := by omega
  rw [hAM1, hAM2] at hAB
  have hb15 : 15 ≤ b := by omega
  have hb18 : b ≤ 18 := by omega
  have hBM1 : b % 10 = b - 10 := by omega
  have hBM2 : (b + y) % 10 = b + y - 10 := by omega
  rw [hBM1, hBM2] at hBC
  have hc10 : 10 ≤ c := by omega
  have hc17 : c ≤ 17 := by omega
  have hCM1 : (c + 1) % 10 = c + 1 - 10 := by omega
  have hCM2 : (c + z) % 10 = c + z - 10 := by omega
  rw [hCM1, hCM2] at hCG
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem zero_one_one_nine_profile
    (a b c x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : 9 = (c + 1) % 10 + (c + z) % 10) :
    a = 8 ∧ b = 16 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by
  have ha9 : a ≤ 9 := by omega
  have hAM1 : a % 10 = a := by omega
  have hAM2 : (a + x) % 10 = a + x := by omega
  rw [hAM1, hAM2] at hAB
  have hb9 : 9 ≤ b := by omega
  have hb18 : b ≤ 18 := by omega
  have hc9 : 9 ≤ c := by omega
  have hc18 : c ≤ 18 := by
    have hM1 := Nat.mod_lt (b + 1) (by decide : 0 < 10)
    have hM2 := Nat.mod_lt (b + y) (by decide : 0 < 10)
    omega
  have hc10 : 10 ≤ c := by
    by_cases hEq : c = 9
    · have hZ : z = 1 := by omega
      simp only [hEq, hZ, Nat.reduceAdd, Nat.reduceMod] at hCG
    · omega
  have hCM1 : (c + 1) % 10 = c + 1 - 10 := by omega
  have hCM2 : (c + z) % 10 = c + z - 10 := by omega
  rw [hCM1, hCM2] at hCG
  have hC14 : c = 14 := by omega
  have hb10 : 10 ≤ b := by
    by_cases hEq : b = 9
    · have hY : y = 1 := by omega
      simp only [hEq, hY, Nat.reduceAdd, Nat.reduceMod] at hBC
      omega
    · omega
  have hBM1 : (b + 1) % 10 = b + 1 - 10 := by omega
  have hBM2 : (b + y) % 10 = b + y - 10 := by omega
  rw [hBM1, hBM2] at hBC
  exact ⟨by omega, by omega, hC14, by omega, by omega, by omega⟩

theorem physical_nine_thirteen_four_sixth_ports
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L 3) (hU3 : u 3 = 13)
    (hG3 : nextColumns (nextColumns (nextColumns u L) L) L 3 = 9)
    (hG4 : nextColumns (nextColumns (nextColumns u L) L) L 4 = 4)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 9) :
    NineThirteenFourUpstream u L := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  have h3L : 3 < L := Nat.lt_of_lt_of_le (by decide : 3 < 6) hL
  have h4L : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 6) hL
  have h5L : 5 < L := Nat.lt_of_lt_of_le (by decide : 5 < 6) hL
  have hL5 : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 6) hL
  have hNamedG4 : nextColumns r L 4 = 4 := hG4
  have hNamedG5 : nextColumns r L 5 = 9 := hG5
  have hLower4 : 4 ≤ nextColumns r L 4 := by
    simpa only [hNamedG4] using (Nat.le_refl (4 : Nat))
  have hRange := physical_thirteen_nine_next_range
    u L hu hL5 hcU hcV hcR hState hU3 hG3 hLower4
  have hExit : u 3 ≠ 9 := by
    intro hNine
    exact (by decide : (13 : Nat) ≠ 9) (hU3.symm.trans hNine)
  have hExisting := neutral_flat_output_nine_exit
    u L 3 hu h3L hcU hcV hcR hState hExit hG3
  have hOldPorts : OutputNineExitPorts (u 3) (v 3) (r 3)
      (carry u 4) (carry v 4) (carry r 4)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := hExisting.2.2
  obtain ⟨hUL4, hVL4, hRL4, _hUB4, _hVB4, _hRB4⟩ :=
    savedNineFourExit[thirteen_exit_ports]
      (u 3) (v 3) (r 3) (carry u 4) (carry v 4) (carry r 4)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hOldPorts hU3
  have hUV4 : v 4 = (u 4 + 1) % 10 + (u 4 + carry u (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL4] using
      folded_emission_no_overflow u L 4 h4L hu.2.2.2.1 hcU
  have hVR4 : r 4 = v 4 % 10 + (v 4 + carry v (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL4, Nat.add_zero] using
      folded_emission_no_overflow v L 4 h4L hv.2.2.2.1 hcV0
  have hRG4 : 4 = (r 4 + 1) % 10 + (r 4 + carry r (L - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL4, hNamedG4] using
      folded_emission_no_overflow r L 4 h4L hr.2.2.2.1 hcR0
  obtain ⟨hU4, hV4, hR4, hUB5, hVB5, hRB5⟩ := seven_eight_four_profile
    (u 4) (v 4) (r 4) (carry u (L - 5)) (carry v (L - 5))
    (carry r (L - 5)) hRange
    (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
    (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)) hUV4 hVR4 hRG4
  have hUL5 : carry u 5 = 0 := by
    change (u 4 + carry u 4) / 10 = 0
    simp only [hU4, hUL4, Nat.reduceAdd, Nat.reduceDiv]
  have hVL5 : carry v 5 = 1 := by
    change (v 4 + carry v 4) / 10 = 1
    simp only [hV4, hVL4, Nat.add_zero, Nat.reduceDiv]
  have hRL5 : carry r 5 = 1 := by
    change (r 4 + carry r 4) / 10 = 1
    simp only [hR4, hRL4, Nat.reduceAdd, Nat.reduceDiv]
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).2
  have hC5 : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).2
  have hUV5 : v 5 = u 5 % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5, Nat.add_zero] using
      folded_emission_no_overflow u L 5 h5L hu.2.2.2.1 hcU
  have hVR5 : r 5 = (v 5 + 1) % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5] using
      folded_emission_no_overflow v L 5 h5L hv.2.2.2.1 hcV0
  have hRG5 : 9 = (r 5 + 1) % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL5, hNamedG5] using
      folded_emission_no_overflow r L 5 h5L hr.2.2.2.1 hcR0
  obtain ⟨hU5, hV5, hR5, hUB6, hVB6, hRB6⟩ := zero_one_one_nine_profile
    (u 5) (v 5) (r 5) (carry u (L - 6)) (carry v (L - 6))
    (carry r (L - 6))
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6)) hA5 hB5 hC5 hUV5 hVR5 hRG5
  have hUL6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    simp only [hU5, hUL5, Nat.add_zero, Nat.reduceDiv]
  have hVL6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    simp only [hV5, hVL5, Nat.reduceAdd, Nat.reduceDiv]
  have hRL6 : carry r 6 = 1 := by
    change (r 5 + carry r 5) / 10 = 1
    simp only [hR5, hRL5, Nat.reduceAdd, Nat.reduceDiv]
  exact ⟨hU4, hU5, hV4, hR4, hV5, hR5, hUL5, hVL5, hRL5,
    hUB5, hVB5, hRB5, hUL6, hVL6, hRL6, hUB6, hVB6, hRB6⟩

private theorem seven_common_source
    (q4 s4 p z low : Nat)
    (h : NineThirteenAncestorCases 7 q4 s4 p z low) :
    q4 = 4 + 9 * p ∧ low = p := by
  rcases h with hFirst | hSecond | hThird | hFourth
  · obtain ⟨_hA, hQ, _hS, hP, _hZ, hLow⟩ := hFirst
    exact ⟨by omega, by omega⟩
  · obtain ⟨_hA, hQ, _hS, hP, _hZ, hLow⟩ := hSecond
    exact ⟨by omega, by omega⟩
  · exact False.elim ((by decide : (7 : Nat) ≠ 8) hThird.1)
  · exact False.elim ((by decide : (7 : Nat) ≠ 8) hFourth.1)

private theorem matched_four_sixth
    (s4 q4 s5 q5 t z : Nat) (hz : z ≤ 1)
    (hBounds : (q4 = 4 ∧ s4 = 11 ∧ 10 ≤ s5 ∧ s5 ≤ 12) ∨
      (q4 = 13 ∧ s4 = 16 ∧ 6 ≤ s5 ∧ s5 ≤ 8))
    (hSource : q5 = 4 + 9 * t)
    (hEmit : q5 = (s5 + 1) % 10 + (s5 + z) % 10) :
    (q4 = 4 ∧ s4 = 11 ∧ q5 = 4 ∧ s5 = 11 ∧ t = 0 ∧ z = 1) ∨
    (q4 = 13 ∧ s4 = 16 ∧ q5 = 13 ∧ s5 = 6 ∧ t = 1 ∧ z = 0) := by
  rcases hBounds with ⟨hQ4, hS4, hLo, hHi⟩ | ⟨hQ4, hS4, hLo, hHi⟩
  · have hM1 : (s5 + 1) % 10 = s5 + 1 - 10 := by omega
    have hM2 : (s5 + z) % 10 = s5 + z - 10 := by omega
    rw [hM1, hM2] at hEmit
    exact Or.inl ⟨hQ4, hS4, by omega, by omega, by omega, by omega⟩
  · have hM1 : (s5 + 1) % 10 = s5 + 1 := by omega
    have hM2 : (s5 + z) % 10 = s5 + z := by omega
    rw [hM1, hM2] at hEmit
    exact Or.inr ⟨hQ4, hS4, by omega, by omega, by omega, by omega⟩

theorem physical_nine_thirteen_four_ancestor_sixth
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hJ : 6 ≤ J)
    (hHistory : AncestorHistory s q u J K L)
    (hPrior : NineThirteenAncestorFifth s q u J K)
    (hBounds : SevenSixthAncestorBounds s q u)
    (hU4 : u 4 = 7) (hU5 : u 5 = 8) :
    AncestorHistory s q u J K L ∧ NineThirteenAncestorFifth s q u J K ∧
    SevenSixthAncestorBounds s q u ∧ NineThirteenFourAncestorSixth s q u J K := by
  have hSavedHistory := hHistory
  have hSavedPrior := hPrior
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIter, _hWhole, hQContract, hSContract⟩ := hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, hSL5,
    hBackQ4, _hFlat4, _hGrow4, hCases⟩ := hPrior
  have hK6 : 6 ≤ K := by simpa only [hKJ] using hJ
  have h4K : 4 < K := Nat.lt_of_lt_of_le (by decide : 4 < 6) hK6
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 6) hK6
  have h5J : 5 < J := Nat.lt_of_lt_of_le (by decide : 5 < 6) hJ
  have h5L : 5 < L := by
    rw [hLK]
    exact Nat.lt_trans h5K (Nat.lt_succ_self K)
  have hCases7 : NineThirteenAncestorCases 7 (q 4) (s 4)
      (carry q (K - 4)) (carry s (J - 5)) (carry q 5) := by
    simpa only [hU4] using hCases
  obtain ⟨hQ4, hQL5⟩ := seven_common_source
    (q 4) (s 4) (carry q (K - 4)) (carry s (J - 5)) (carry q 5) hCases7
  have hQBit4 := carry_bounded q K hq.2.2.1 (K - 4) (Nat.sub_le K 4)
  have hQBit5 := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hQBit6 := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hBackQ5 : carry q (K - 5) = (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay4 : extended q K (K - 5) =
      (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hPrevious : SevenColumn.carry (4 + 9 * carry q (K - 4))
      (carry q (K - 5)) = carry q (K - 4) := by
    simpa only [SevenColumn.carry, hQ4] using hBackQ4.symm
  have hMapQ5 : nextColumns q K 5 = u 5 := hMapQ 5 h5L
  have hEmit5 : 4 + 4 =
      SevenColumn.lowDigit (q 5) (carry q (K - 4)) +
      SevenColumn.lowDigit (4 + 9 * carry q (K - 4)) (carry q (K - 5)) := by
    have hEmit := folded_emission_overflow q K 5 h5K hQContract.1
    simpa only [SevenColumn.lowDigit, hDelay4, hQL5, hQ4] using
      hU5.symm.trans (hMapQ5.symm.trans hEmit)
  have hCurrent : SevenColumn.carry (q 5) (carry q (K - 6)) =
      carry q (K - 5) := hBackQ5.symm
  have hBalanced := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    4 4 (carry q (K - 4)) (q 5) (carry q (K - 5)) (carry q (K - 6))
    (by decide) (by decide) (Nat.lt_succ_of_le hQBit4)
    (Nat.lt_succ_of_le (hq.2.2.1 5 h5K))
    (Nat.lt_succ_of_le hQBit5) (Nat.lt_succ_of_le hQBit6)
    hPrevious hEmit5 hCurrent
  have hQ5 : q 5 = 4 + 9 * carry q (K - 5) := hBalanced.1
  have hQL6 : carry q 6 = carry q (K - 5) := by
    change (q 5 + carry q 5) / 10 = carry q (K - 5)
    rw [hQL5]
    exact hBalanced.2
  have hMapS5 : nextColumns s J 5 = q 5 := hMapS 5 h5K
  have hS5Emit : q 5 = (s 5 + 1) % 10 + (s 5 + carry s (J - 6)) % 10 := by
    have hEmit := folded_emission_no_overflow s J 5 h5J hs.2.2.2.1 hSContract.1
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL5] using hMapS5.symm.trans hEmit
  have hMatched := matched_four_sixth (s 4) (q 4) (s 5) (q 5)
    (carry q (K - 5)) (carry s (J - 6))
    (carry_bounded s J hs.2.2.1 (J - 6) (Nat.sub_le J 6))
    (hBounds hU4).2 hQ5 hS5Emit
  refine ⟨hSavedHistory, hSavedPrior, hBounds, hU4, hU5, hQ5, hQL6, ?_⟩
  rcases hMatched with hFirst | hSecond
  · obtain ⟨hQ4First, hS4, hQ5First, hS5, hQB5, hSB6⟩ := hFirst
    exact Or.inl ⟨hQ4First, hS4, hQ5First, hS5, hQB5, hQL6.trans hQB5, hSB6⟩
  · obtain ⟨hQ4Second, hS4, hQ5Second, hS5, hQB5, hSB6⟩ := hSecond
    exact Or.inr ⟨hQ4Second, hS4, hQ5Second, hS5, hQB5, hQL6.trans hQB5, hSB6⟩

#print axioms physical_nine_thirteen_four_sixth_ports
#print axioms physical_nine_thirteen_four_ancestor_sixth
end P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
