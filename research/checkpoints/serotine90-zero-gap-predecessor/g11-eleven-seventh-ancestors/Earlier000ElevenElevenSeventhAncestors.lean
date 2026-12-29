import P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
import P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
The SAME S4=14,S5=7 edge fixes its earlier parent's fifth source and
bounds S6 between1 and12. The retained S/Q/U maps then leave exactly
three G5=7 ancestor alternatives and four G5=16 alternatives.
Existing generic growing balance/bounds are consumed directly. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000FiveSevenFourIncomingGrowth
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def ElevenElevenSeventhAncestorCases
    (s q u : Nat → Nat) (J K g5 : Nat) : Prop :=
  (g5 = 7 ∧
    ((u 6 = 5 ∧ q 6 = 9 ∧ s 6 = 4 ∧
      carry q (K - 6) = 0 ∧ carry q (K - 7) = 0 ∧ carry s (J - 7) = 1) ∨
     (u 6 = 6 ∧ q 6 = 9 ∧ s 6 = 4 ∧
      carry q (K - 6) = 1 ∧ carry q (K - 7) = 1 ∧ carry s (J - 7) = 1) ∨
     (u 6 = 7 ∧ q 6 = 10 ∧ s 6 = 5 ∧
      carry q (K - 6) = 1 ∧ carry s (J - 7) = 0))) ∨
  (g5 = 16 ∧
    ((u 6 = 7 ∧ q 6 = 9 ∧ s 6 = 9 ∧
      carry q (K - 6) = 1 ∧ carry q (K - 7) = 1 ∧ carry s (J - 7) = 1) ∨
     (u 6 = 7 ∧ q 6 = 0 ∧ s 6 = 10 ∧
      carry q (K - 6) = 0 ∧ carry s (J - 7) = 0) ∨
     (u 6 = 8 ∧ q 6 = 1 ∧ s 6 = 10 ∧
      carry q (K - 6) = 0 ∧ carry s (J - 7) = 1) ∨
     (u 6 = 9 ∧ q 6 = 2 ∧ s 6 = 11 ∧
      carry q (K - 6) = 0 ∧ carry s (J - 7) = 0)))

/-- Keep both whole earlier growing contracts, then use the existing generic
balance at A=5,B=2 and the existing generic output bound at A=2. -/
theorem growing_fourteen_seven_next_ports
    (b : Nat → Nat) (H : Nat) (hb : Admissible H b) (hH : 7 ≤ H)
    (hPrior : FiveSevenFourGrowingIncoming b H)
    (hPorts : TenElevenGrowingPorts b H)
    (hS4 : nextColumns b H 4 = 14)
    (hS5 : nextColumns b H 5 = 7) :
    FiveSevenFourGrowingIncoming b H ∧ TenElevenGrowingPorts b H ∧
    b 5 = 2 + 9 * carry b (H - 5) ∧
    carry b 6 = carry b (H - 5) ∧
    (1 ≤ nextColumns b H 6 ∧ nextColumns b H 6 ≤ 12) := by
  have hSavedPrior := hPrior
  have hSavedPorts := hPorts
  have hGrow : carry b H = 1 := hPrior.1
  obtain ⟨_hS3, _hSRange, _hB3, _hBLow4, _hBOrdinary3, _hConditional,
    hB4Raw, hBLow5, _hBBack3, hBBack4, _hBoundary, _hSLo, _hSHi⟩ := hPorts
  have hB4 : b 4 = 5 + 9 * carry b (H - 4) := by
    simpa only [hS4, Nat.reduceSub] using hB4Raw
  have h4H : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 7) hH
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 7) hH
  have h6H : 6 < H := Nat.lt_of_lt_of_le (by decide : 6 < 7) hH
  have hBit4 := carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)
  have hBit5 := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBit6 := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hBack5 : carry b (H - 5) = (b 5 + carry b (H - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 5 h5H hb.2.2.2.1).2
  have hDelay4 : extended b H (H - 5) =
      (b 4 + carry b (H - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 4 h4H hb.2.2.2.1
  have hPrevious : SevenColumn.carry (5 + 9 * carry b (H - 4))
      (carry b (H - 5)) = carry b (H - 4) := by
    simpa only [SevenColumn.carry, hB4] using hBBack4.symm
  have hEmit5 : 5 + 2 =
      SevenColumn.lowDigit (b 5) (carry b (H - 4)) +
      SevenColumn.lowDigit (5 + 9 * carry b (H - 4)) (carry b (H - 5)) := by
    simpa only [SevenColumn.lowDigit, hDelay4, hBLow5, hB4] using
      hS5.symm.trans (folded_emission_overflow b H 5 h5H hGrow)
  have hReverse : SevenColumn.carry (b 5) (carry b (H - 6)) =
      carry b (H - 5) := hBack5.symm
  have hBalanced := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
    5 2 (carry b (H - 4)) (b 5) (carry b (H - 5)) (carry b (H - 6))
    (by decide) (by decide) (Nat.lt_succ_of_le hBit4)
    (Nat.lt_succ_of_le (hb.2.2.1 5 h5H))
    (Nat.lt_succ_of_le hBit5) (Nat.lt_succ_of_le hBit6)
    hPrevious hEmit5 hReverse
  have hB5 : b 5 = 2 + 9 * carry b (H - 5) := hBalanced.1
  have hBLow6 : carry b 6 = carry b (H - 5) := by
    change (b 5 + carry b 5) / 10 = carry b (H - 5)
    rw [hBLow5]
    exact hBalanced.2
  have hDelay5 : extended b H (H - 6) =
      (b 5 + carry b (H - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 5 h5H hb.2.2.2.1
  have hPrevious6 : SevenColumn.carry (2 + 9 * carry b (H - 5))
      (carry b (H - 6)) = carry b (H - 5) := by
    simpa only [SevenColumn.carry, hB5] using hBack5.symm
  have hEmit6 : nextColumns b H 6 =
      SevenColumn.lowDigit (b 6) (carry b (H - 5)) +
      SevenColumn.lowDigit (2 + 9 * carry b (H - 5)) (carry b (H - 6)) := by
    simpa only [SevenColumn.lowDigit, hDelay5, hBLow6, hB5] using
      folded_emission_overflow b H 6 h6H hGrow
  have hBounds := Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    2 (carry b (H - 5)) (nextColumns b H 6) (b 6) (carry b (H - 6))
    (Nat.lt_succ_of_le hBit5) (Nat.lt_succ_of_le hBit6) hPrevious6 hEmit6
  exact ⟨hSavedPrior, hSavedPorts, hB5, hBLow6,
    Nat.le_of_succ_le_succ hBounds.1, hBounds.2⟩

private theorem low_five_six_zero (a x : Nat)
    (ha : a = 5 ∨ a = 6) (hx : x ≤ 1) : (a + x) / 10 = 0 := by
  rcases ha with rfl | rfl <;> omega

private theorem low_eleven_thirteen_one (a x : Nat)
    (ha : a = 11 ∨ a = 13) (hx : x ≤ 1) : (a + x) / 10 = 1 := by
  rcases ha with rfl | rfl <;> omega

private theorem seven_next_upper
    (a b c x y z : Nat) (hy : y ≤ 1)
    (hA : 0 = (a + x) / 10) (hC : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) : a ≤ 7 := by
  have hABLinear : b = 2 * a + x := by omega
  have hB18 : b ≤ 18 := by omega
  by_cases hHigh : 8 ≤ a
  · have hB16 : 16 ≤ b := by omega
    have hBCLinear : c + 20 = 2 * b + 1 + y := by omega
    omega
  · omega

private theorem sixteen_next_range
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10) (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) : 7 ≤ a ∧ a ≤ 9 := by
  have hA9 : a ≤ 9 := by omega
  have hABLinear : b = 2 * a + x := by omega
  have hLower : 7 ≤ a := by
    by_cases hLow : a ≤ 6
    · have hB13 : b ≤ 13 := by omega
      have hB9 : 9 ≤ b := by omega
      by_cases hEq : b = 9
      · have hY : y = 1 := by omega
        have hC0 : c = 0 := by
          simpa only [hEq, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
        omega
      · have hB10 : 10 ≤ b := by omega
        have hBCLinear : c + 20 = 2 * b + 1 + y := by omega
        omega
    · omega
  exact ⟨hLower, hA9⟩

private theorem seven_ancestor_values
    (s q u A x y : Nat) (hA : A ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hs : 1 ≤ s) (hu : u ≤ 7)
    (hS : 0 = (s + y) / 10)
    (hQ : q = s % 10 + (s + y) % 10)
    (hBack : A = (q + x) / 10)
    (hEmit : u = (q + 1) % 10 + (15 + A) % 10) :
    (u = 5 ∧ q = 9 ∧ s = 4 ∧ A = 0 ∧ x = 0 ∧ y = 1) ∨
    (u = 6 ∧ q = 9 ∧ s = 4 ∧ A = 1 ∧ x = 1 ∧ y = 1) ∨
    (u = 7 ∧ q = 10 ∧ s = 5 ∧ A = 1 ∧ y = 0) := by
  have hLinear : q = 2 * s + y := by omega
  have hDelay : (15 + A) % 10 = 5 + A := by omega
  rcases bit_cases A hA with hZero | hOne
  · subst A
    have hQ9 : q = 9 := by omega
    exact Or.inl ⟨by omega, hQ9, by omega, rfl, by omega, by omega⟩
  · subst A
    by_cases hQ9 : q = 9
    · exact Or.inr (Or.inl ⟨by omega, hQ9, by omega, rfl, by omega, by omega⟩)
    · have hQ10 : q = 10 := by omega
      exact Or.inr (Or.inr ⟨by omega, hQ10, by omega, rfl, by omega⟩)

private theorem sixteen_ancestor_values
    (s q u A x y : Nat) (hA : A ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hs : s ≤ 12) (hu : 7 ≤ u ∧ u ≤ 9)
    (hS : 1 = (s + y) / 10)
    (hQ : q = s % 10 + (s + y) % 10)
    (hBack : A = (q + x) / 10)
    (hEmit : u = (q + 1) % 10 + (16 + A) % 10) :
    (u = 7 ∧ q = 9 ∧ s = 9 ∧ A = 1 ∧ x = 1 ∧ y = 1) ∨
    (u = 7 ∧ q = 0 ∧ s = 10 ∧ A = 0 ∧ y = 0) ∨
    (u = 8 ∧ q = 1 ∧ s = 10 ∧ A = 0 ∧ y = 1) ∨
    (u = 9 ∧ q = 2 ∧ s = 11 ∧ A = 0 ∧ y = 0) := by
  have hCases : s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 := by omega
  have hDelay : (16 + A) % 10 = 6 + A := by omega
  rcases hCases with hNine | hTen | hEleven | hTwelve
  · subst s
    have hY : y = 1 := by omega
    have hQ9 : q = 9 := by
      simpa only [hY, Nat.reduceAdd, Nat.reduceMod] using hQ
    exact Or.inl ⟨by omega, hQ9, rfl, by omega, by omega, hY⟩
  · subst s
    have hQY : q = y := by omega
    have hA0 : A = 0 := by omega
    rcases bit_cases y hy with hZero | hOne
    · exact Or.inr (Or.inl ⟨by omega, by omega, rfl, hA0, hZero⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, hA0, hOne⟩))
  · subst s
    have hQY : q = 2 + y := by omega
    have hA0 : A = 0 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl, hA0, by omega⟩))
  · subst s
    have hQY : q = 4 + y := by omega
    have hA0 : A = 0 := by omega
    omega

/-- Retain both complete supplied sixth contracts and the SAME S6 bound.
All seven next-ancestor alternatives keep their original reflected ports. -/
theorem physical_eleven_eleven_seventh_ancestors
    (s q u : Nat → Nat) (J K L g5 : Nat)
    (hs : Admissible J s) (hq : Admissible K q) (hu : Admissible L u)
    (hK : 7 ≤ K)
    (hAncestor : ElevenElevenAncestorSixth s q u J K L)
    (hSixth : ElevenElevenSixthCases u L g5)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hS6 : 1 ≤ s 6 ∧ s 6 ≤ 12) :
    ElevenElevenAncestorSixth s q u J K L ∧ ElevenElevenSixthCases u L g5 ∧
    (1 ≤ s 6 ∧ s 6 ≤ 12) ∧ ElevenElevenSeventhAncestorCases s q u J K g5 := by
  have hSavedAncestor := hAncestor
  have hSavedSixth := hSixth
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨hHistory, _hOldPorts, _hS4, _hQ4, _hS5,
    _hSBack5, _hQBack5, hSLow6, hQLow6, hCases5⟩ := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS,
    _hIterWidth, _hIterMap, hQContract, hSContract⟩ := hHistory
  have hGrow : carry q K = 1 := hQContract.1
  have hFlat : carry s J = 0 := hSContract.1
  have hL7 : 7 ≤ L := by
    rw [hLK]
    exact Nat.le_trans hK (Nat.le_succ K)
  have h5L : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 7) hL7
  have h5K : 5 < K := Nat.lt_of_lt_of_le (by decide : 5 < 7) hK
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have h6J : 6 < J := by simpa only [hKJ] using h6K
  have h6L : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL7
  have hU5Cases : u 5 = 5 ∨ u 5 = 6 := by
    rcases hSixth with hSeven | hSixteen
    · exact Or.inl hSeven.2.1
    · exact Or.inr hSixteen.2.1
  have hV5Cases : v 5 = 11 ∨ v 5 = 13 := by
    rcases hSixth with hSeven | hSixteen
    · exact Or.inl hSeven.2.2.1
    · exact Or.inr hSixteen.2.2.1
  have hULow6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    exact low_five_six_zero _ _ hU5Cases (carry_bounded u L hu.2.2.1 5 h5L)
  have hVLow6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    exact low_eleven_thirteen_one _ _ hV5Cases (carry_bounded v L hv.2.2.1 5 h5L)
  have hUBack6 : carry u (L - 6) = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hVBack6 : carry v (L - 6) = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hRBack6 : carry r (L - 6) = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hUV6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hVR6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow6] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hcV0
  have hSBack6 : carry s (J - 6) = (s 6 + carry s (J - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).2
  have hMapS6 : nextColumns s J 6 = q 6 := hMapS 6 h6K
  have hS6Emit : q 6 = s 6 % 10 + (s 6 + carry s (J - 7)) % 10 := by
    have hEmit := folded_emission_no_overflow s J 6 h6J hs.2.2.2.1 hFlat
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSLow6, Nat.add_zero] using
      hMapS6.symm.trans hEmit
  have hQBack6 : carry q (K - 6) = (q 6 + carry q (K - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 6 h6K hq.2.2.2.1).2
  have hDelayQ5 : extended q K (K - 6) =
      (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hMapQ6 : nextColumns q K 6 = u 6 := hMapQ 6 h6L
  have hQ6Emit : u 6 =
      (q 6 + 1) % 10 + (q 5 + carry q (K - 6)) % 10 := by
    have hEmit := folded_emission_overflow q K 6 h6K hGrow
    simpa only [hQLow6, hDelayQ5] using hMapQ6.symm.trans hEmit
  have hQBit6 := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hQBit7 := carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7)
  have hSBit7 := carry_bounded s J hs.2.2.1 (J - 7) (Nat.sub_le J 7)
  have hUBit7 := carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hVBit7 := carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hRBit7 := carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7)
  rcases hSixth with hSeven | hSixteen
  · obtain ⟨hG5, hU5, _hV5, _hR5, hUB6, _hVB6, hRB6Raw⟩ := hSeven
    have hRB6 : carry r (L - 6) = 0 := hRB6Raw
    have hA6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
      simpa only [hUB6] using hUBack6
    have hC6 : 0 = (r 6 + carry r (L - 7)) / 10 := by
      simpa only [hRB6] using hRBack6
    have hUUpper : u 6 ≤ 7 := seven_next_upper (u 6) (v 6) (r 6)
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
      hVBit7 hA6 hC6 hUV6 hVR6
    have hMatch : q 5 = 15 ∧ carry s (J - 6) = 0 := by
      rcases hCases5 with hFive | hSix
      · exact ⟨hFive.2.1, hFive.2.2⟩
      · exact ((by decide : (5 : Nat) ≠ 6) (hU5.symm.trans hSix.1)).elim
    have hS0 : 0 = (s 6 + carry s (J - 7)) / 10 := by
      simpa only [hMatch.2] using hSBack6
    have hEmit15 : u 6 =
        (q 6 + 1) % 10 + (15 + carry q (K - 6)) % 10 := by
      simpa only [hMatch.1] using hQ6Emit
    have hValues := seven_ancestor_values (s 6) (q 6) (u 6)
      (carry q (K - 6)) (carry q (K - 7)) (carry s (J - 7))
      hQBit6 hQBit7 hSBit7 hS6.1 hUUpper hS0 hS6Emit hQBack6 hEmit15
    exact ⟨hSavedAncestor, hSavedSixth, hS6, Or.inl ⟨hG5, hValues⟩⟩
  · obtain ⟨hG5, hU5, _hV5, _hR5, hUB6, hVB6Raw, hRB6Raw⟩ := hSixteen
    have hVB6 : carry v (L - 6) = 1 := hVB6Raw
    have hRB6 : carry r (L - 6) = 1 := hRB6Raw
    have hA6 : 0 = (u 6 + carry u (L - 7)) / 10 := by
      simpa only [hUB6] using hUBack6
    have hB6 : 1 = (v 6 + carry v (L - 7)) / 10 := by
      simpa only [hVB6] using hVBack6
    have hC6 : 1 = (r 6 + carry r (L - 7)) / 10 := by
      simpa only [hRB6] using hRBack6
    have hURange := sixteen_next_range (u 6) (v 6) (r 6)
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
      hUBit7 hVBit7 hRBit7 hA6 hB6 hC6 hUV6 hVR6
    have hMatch : q 5 = 16 ∧ carry s (J - 6) = 1 := by
      rcases hCases5 with hFive | hSix
      · exact ((by decide : (6 : Nat) ≠ 5) (hU5.symm.trans hFive.1)).elim
      · exact ⟨hSix.2.1, hSix.2.2⟩
    have hS1 : 1 = (s 6 + carry s (J - 7)) / 10 := by
      simpa only [hMatch.2] using hSBack6
    have hEmit16 : u 6 =
        (q 6 + 1) % 10 + (16 + carry q (K - 6)) % 10 := by
      simpa only [hMatch.1] using hQ6Emit
    have hValues := sixteen_ancestor_values (s 6) (q 6) (u 6)
      (carry q (K - 6)) (carry q (K - 7)) (carry s (J - 7))
      hQBit6 hQBit7 hSBit7 hS6.2 hURange hS1 hS6Emit hQBack6 hEmit16
    exact ⟨hSavedAncestor, hSavedSixth, hS6, Or.inr ⟨hG5, hValues⟩⟩

#print axioms growing_fourteen_seven_next_ports
#print axioms physical_eleven_eleven_seventh_ancestors
end P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors
