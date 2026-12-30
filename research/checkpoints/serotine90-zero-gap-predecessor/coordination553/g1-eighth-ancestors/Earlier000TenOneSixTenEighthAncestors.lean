import P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhAncestors
import P196.Actual196FourteenSourceNineReturnSlice03
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail

/-! SOURCE_ONLY_UNCOMPILED.
The SAME three seventh-ancestor rows acquire eighth-column correlations.
Existing Slice03 balances and b074 output bounds are applied to the original B.
The candidate S7=8,S8=5 is excluded by the accepted general nine-tail theorem
at B index 8. No growing inverse or nine-tail recurrence is reproved.
The elementary high-region implication used for the actual U/V edge is prior
local arithmetic; this file exposes only the new matched ancestor conclusion.
Every width, reflection, and ordinary carry remains at its original row. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenGrowingAncestorFifth
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhAncestors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def FirstEighthValues (a v w x y z : Nat) : Prop :=
  (a = 9 ∧ v = 9 ∧ w = 17 + y ∧ x = 1 ∧ z = y) ∨
  (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 1 ∧ y = 0)

def SecondEighthValues (a v w x y : Nat) : Prop :=
  (a = 7 ∧ v = 15 ∧ w = 14 ∧ x = 1 ∧ y = 1) ∨
  (a = 8 ∧ v = 16 ∧ w = 15 ∧ x = 0 ∧ y = 1) ∨
  (a = 8 ∧ v = 17 ∧ w = 16 ∧ x = 1 ∧ y = 1) ∨
  (a = 9 ∧ v = 18 ∧ w = 17 ∧ x = 0 ∧ y = 1)

def ThirdEighthValues (a v w x y z : Nat) : Prop :=
  (a = 10 ∧ v = 1 ∧ w = 9 ∧ x = 0 ∧ y = 0) ∨
  (a = 12 ∧ v = 6 ∧ w = 14 ∧ x = 1 ∧ y = 0) ∨
  (a = 13 ∧ v = 7 ∧ w = 15 ∧ x = 0 ∧ y = 0) ∨
  (a = 13 ∧ v = 8 ∧ w = 16 ∧ x = 1 ∧ y = 0) ∨
  (a = 14 ∧ v = 9 ∧ w = 17 + y ∧ x = 0 ∧ z = y) ∨
  (a = 14 ∧ v = 10 ∧ w = 9 ∧ x = 1 ∧ y = 1) ∨
  (a = 17 ∧ v = 15 ∧ w = 14 ∧ x = 0 ∧ y = 1) ∨
  (a = 17 ∧ v = 16 ∧ w = 15 ∧ x = 1 ∧ y = 1)

def EighthOlderPorts (b : Nat → Nat) (H C D : Nat) : Prop :=
  b 6 = C + 9 * carry b (H - 6) ∧
  carry b 7 = carry b (H - 6) ∧
  b 7 = D + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)

def SixTenAncestorEighthPorts (b s q u : Nat → Nat) (H J K : Nat) : Prop :=
  9 ≤ H ∧ b 5 = 8 + 9 * carry b (H - 5) ∧
  carry b 6 = carry b (H - 5) ∧
  ((s 7 = 3 ∧ EighthOlderPorts b H 2 1 ∧ s 8 ≤ 11 ∧
      FirstEighthValues (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9))) ∨
   (s 7 = 8 ∧ EighthOlderPorts b H 2 6 ∧ 5 ≤ s 8 ∧ s 8 ≤ 16 ∧
      SecondEighthValues (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8))) ∨
   (s 7 = 13 ∧ EighthOlderPorts b H 6 7 ∧ 6 ≤ s 8 ∧ s 8 ≤ 17 ∧
      ThirdEighthValues (s 8) (q 8) (u 8) (carry s (J - 9))
        (carry q (K - 8)) (carry q (K - 9))))

private theorem first_eighth_values
    (a v w x y z : Nat)
    (ha : a ≤ 11) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hs : 1 = (a + x) / 10)
    (hv : v = a % 10 + (a + x) % 10)
    (hw : w = v % 10 + (8 + y) % 10)
    (hq : y = (v + z) / 10)
    (hGap : w = 9 ∨ 14 ≤ w) :
    FirstEighthValues a v w x y z := by
  have hxCases : x = 0 ∨ x = 1 := by omega
  have hyCases : y = 0 ∨ y = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  unfold FirstEighthValues
  rcases hxCases with rfl | rfl <;>
    rcases hyCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hGap with hNine | hHigh <;> omega

private theorem second_eighth_values
    (a v w x y z : Nat)
    (ha : 5 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hs : 0 = (a + x) / 10)
    (hv : v = a % 10 + (a + x) % 10)
    (hw : w = (v + 1) % 10 + (17 + y) % 10)
    (hq : y = (v + z) / 10)
    (hGap : w = 9 ∨ 14 ≤ w) :
    (a = 5 ∧ v = 10 ∧ w = 9 ∧ x = 0 ∧ y = 1) ∨
      SecondEighthValues a v w x y := by
  have hxCases : x = 0 ∨ x = 1 := by omega
  have hyCases : y = 0 ∨ y = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  unfold SecondEighthValues
  rcases hxCases with rfl | rfl <;>
    rcases hyCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hGap with hNine | hHigh <;> omega

private theorem third_eighth_values
    (a v w x y z : Nat)
    (ha : a ≤ 17) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hs : 1 = (a + x) / 10)
    (hv : v = (a + 1) % 10 + (a + x) % 10)
    (hw : w = v % 10 + (8 + y) % 10)
    (hq : y = (v + z) / 10)
    (hGap : w = 9 ∨ 14 ≤ w) :
    ThirdEighthValues a v w x y z := by
  have hxCases : x = 0 ∨ x = 1 := by omega
  have hyCases : y = 0 ∨ y = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  unfold ThirdEighthValues
  rcases hxCases with rfl | rfl <;>
    rcases hyCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    rcases hGap with hNine | hHigh <;> omega

private theorem back_succ_index (H i : Nat) (hi : i < H) :
    H - (i + 1) + 1 = H - i := by
  omega

private theorem seventh_width_nine
    (s : Nat → Nat) (H J : Nat)
    (hs : Admissible J s) (hH : 8 ≤ H) (hJH : J = H + 1)
    (hS1 : s 1 = 7) (hS7 : s 7 = 3 ∨ s 7 = 8 ∨ s 7 = 13) :
    9 ≤ H := by
  by_cases hNine : 9 ≤ H
  · exact hNine
  · have hH8 : H = 8 := by omega
    have hJ9 : J = 9 := by omega
    have hSym := hs.2.2.2.1 1 (by omega)
    have hIndex : J - 1 - 1 = 7 := by omega
    rw [hIndex, hS1] at hSym
    rcases hS7 with hThree | hEight | hThirteen <;> omega

private theorem five_from_six_seed
    (p a z r : Nat) (hp : p ≤ 1) (_ha : a ≤ 18)
    (hz : z ≤ 1) (_hr : r ≤ 1)
    (hv : 5 = (a + p) % 10 + (6 + 9 * p + z) % 10)
    (hReverse : z = (a + r) / 10) :
    p = 1 ∧ a = 9 ∧ z = 0 ∧ r = 0 := by
  have hpCases : p = 0 ∨ p = 1 := by omega
  rcases hpCases with rfl | rfl
  · omega
  · have hzCases : z = 0 ∨ z = 1 := by omega
    rcases hzCases with rfl | rfl <;> omega

private theorem two_saved_older_balances
    (b s : Nat → Nat) (H J C D : Nat)
    (hb : Admissible H b) (hH : 9 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hB5 : b 5 = 8 + 9 * carry b (H - 5))
    (hLow6 : carry b 6 = carry b (H - 5))
    (hC : 1 ≤ C) (hC8 : C ≤ 8) (hD : 1 ≤ D) (hD8 : D ≤ 8)
    (hS6 : s 6 = 8 + C) (hS7 : s 7 = C + D) :
    EighthOlderPorts b H C D ∧ D ≤ s 8 + 1 ∧ s 8 ≤ D + 10 := by
  have hHJ : H < J := by
    rw [hJH]
    exact Nat.lt_succ_self H
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 9) hH
  have h6H : 6 < H := Nat.lt_of_lt_of_le (by decide : 6 < 9) hH
  have h7H : 7 < H := Nat.lt_of_lt_of_le (by decide : 7 < 9) hH
  have h8H : 8 < H := Nat.lt_of_lt_of_le (by decide : 8 < 9) hH
  have hBit5 := carry_bounded b H hb.2.2.1 (H - 5) (Nat.sub_le H 5)
  have hBit6 := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hBit7 := carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7)
  have hBit8 := carry_bounded b H hb.2.2.1 (H - 8) (Nat.sub_le H 8)
  have hUpper6 : carry b (H - 6 + 1) = carry b (H - 5) := by
    simpa only [Nat.reduceAdd] using congrArg (carry b) (back_succ_index H 5 h5H)
  have hEmit6 : nextColumns b H 6 = 8 + C :=
    (hMap 6 (Nat.lt_trans h6H hHJ)).trans hS6
  have hSix :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      b H 6 8 C (carry b (H - 5)) hb (by decide) h6H hGrow
      hC hC8 (Nat.lt_succ_of_le hBit5) hB5 hLow6 hUpper6 hEmit6
  have hB6 : b 6 = C + 9 * carry b (H - 6) := hSix.1
  have hLow7 : carry b 7 = carry b (H - 6) := hSix.2
  have hUpper7 : carry b (H - 7 + 1) = carry b (H - 6) := by
    simpa only [Nat.reduceAdd] using congrArg (carry b) (back_succ_index H 6 h6H)
  have hEmit7 : nextColumns b H 7 = C + D :=
    (hMap 7 (Nat.lt_trans h7H hHJ)).trans hS7
  have hSeven :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      b H 7 C D (carry b (H - 6)) hb (by decide) h7H hGrow
      hD hD8 (Nat.lt_succ_of_le hBit6) hB6 hLow7 hUpper7 hEmit7
  have hB7 : b 7 = D + 9 * carry b (H - 7) := hSeven.1
  have hLow8 : carry b 8 = carry b (H - 7) := hSeven.2
  have hDelay8 : extended b H (H - 8) =
      (b 7 + carry b (H - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 7 h7H hb.2.2.2.1
  have hPrevious8 :
      SevenColumn.carry (D + 9 * carry b (H - 7))
        (carry b (H - 8)) = carry b (H - 7) := by
    simpa only [SevenColumn.carry, hB7, Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 7 h7H hb.2.2.2.1).2.symm
  have hEmission8 : s 8 =
      SevenColumn.lowDigit (b 8) (carry b (H - 7)) +
      SevenColumn.lowDigit (D + 9 * carry b (H - 7)) (carry b (H - 8)) := by
    simpa only [SevenColumn.lowDigit, hDelay8, hLow8, hB7] using
      (hMap 8 (Nat.lt_trans h8H hHJ)).symm.trans
        (folded_emission_overflow b H 8 h8H hGrow)
  have hBound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      D (carry b (H - 7)) (s 8) (b 8) (carry b (H - 8))
      (Nat.lt_succ_of_le hBit7) (Nat.lt_succ_of_le hBit8)
      hPrevious8 hEmission8
  exact ⟨⟨hB6, hLow7, hB7, hLow8⟩, hBound.1, hBound.2⟩

private theorem older_five_eighth_impossible
    (b s : Nat → Nat) (H J : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hH : 9 ≤ H) (hJH : J = H + 1)
    (hGrow : carry b H = 1)
    (hMap : ∀ i, i < J → nextColumns b H i = s i)
    (hS0 : s 0 = 5)
    (hB7 : b 7 = 6 + 9 * carry b (H - 7))
    (hLow8 : carry b 8 = carry b (H - 7))
    (hS8 : s 8 = 5) (hSB9 : carry s (J - 9) = 0) : False := by
  have hHJ : H < J := by
    rw [hJH]
    exact Nat.lt_succ_self H
  have h7H : 7 < H := Nat.lt_of_lt_of_le (by decide : 7 < 9) hH
  have h8H : 8 < H := Nat.lt_of_lt_of_le (by decide : 8 < 9) hH
  have hDelay8 : extended b H (H - 8) =
      (b 7 + carry b (H - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update b H 7 h7H hb.2.2.2.1
  have hEmit8 : 5 =
      (b 8 + carry b (H - 7)) % 10 +
      (6 + 9 * carry b (H - 7) + carry b (H - 8)) % 10 := by
    simpa only [hS8, hDelay8, hLow8, hB7] using
      (hMap 8 (Nat.lt_trans h8H hHJ)).symm.trans
        (folded_emission_overflow b H 8 h8H hGrow)
  have hReverse8 : carry b (H - 8) =
      (b 8 + carry b (H - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 8 h8H hb.2.2.2.1).2
  have hSeed := five_from_six_seed
    (carry b (H - 7)) (b 8) (carry b (H - 8)) (carry b (H - 9))
    (carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7))
    (hb.2.2.1 8 h8H)
    (carry_bounded b H hb.2.2.1 (H - 8) (Nat.sub_le H 8))
    (carry_bounded b H hb.2.2.1 (H - 9) (Nat.sub_le H 9))
    hEmit8 hReverse8
  have hLow9 : carry b 9 = 1 := by
    change (b 8 + carry b 8) / 10 = 1
    rw [hLow8, hSeed.1, hSeed.2.1]
  have hHead : b 0 ≠ 9 := by
    intro hNine
    have h0 := (hMap 0 hs.1).symm.trans
      (folded_emission_overflow b H 0 hb.1 hGrow)
    have hImpossible : (5 : Nat) = 10 := by
      simpa [hS0, hNine, DecimalDigits.carry, extended, hGrow] using h0
    cases hImpossible
  exact P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail.growing_nine_tail_from_index
    b s H J 8 hb hs hJH h8H hGrow hMap hHead hSeed.2.1
    hLow9 hSeed.2.2.2 hSB9

theorem physical_ten_one_six_ten_eighth_ancestors
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : AncestorHistory s q u J K L)
    (hGrowB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hOldPorts : TenElevenGrowingPorts b H)
    (hS4 : s 4 = 12) (hS5 : s 5 = 11)
    (hSeventh : SixTenAncestorSeventhPorts s q J K)
    (hcU : carry u L = 0) (hUL8 : carry u 8 = 0)
    (hUB8 : carry u (L - 8) = 1)
    (hVB8 : carry (nextColumns u L) (L - 8) = 1) :
    (AncestorHistory s q u J K L ∧ TenElevenGrowingPorts b H ∧
      SixTenAncestorSeventhPorts s q J K) ∧
    SixTenAncestorEighthPorts b s q u H J K := by
  refine ⟨⟨hHistory, hOldPorts, hSeventh⟩, ?_⟩
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hMapQ, hMapS, _hIter, _hWhole,
    hQContract, hSContract⟩ := hHistory
  obtain ⟨hSFlat, _hSWidth, hS0, hS1, _hS2, _hSL1, _hSL2, _hSL3,
    _hSB1, _hSB2, _hSB3⟩ := hSContract
  have hQGrow : carry q K = 1 := hQContract.1
  obtain ⟨_hQ6Form, _hQL7, hQ7Form, hQL8, hSL7, hRows⟩ := hSeventh
  have hS7Cases : s 7 = 3 ∨ s 7 = 8 ∨ s 7 = 13 := by
    rcases hRows with hFirst | hSecond | hThird
    · exact Or.inl hFirst.2.2.2.1
    · exact Or.inr (Or.inl hSecond.2.2.2.1)
    · exact Or.inr (Or.inr hThird.2.2.2.1)
  have hH9 := seventh_width_nine s H J hs hH hJH hS1 hS7Cases
  have hHJ : H < J := by
    rw [hJH]
    exact Nat.lt_succ_self H
  have h4H : 4 < H := Nat.lt_of_lt_of_le (by decide : 4 < 9) hH9
  have h5H : 5 < H := Nat.lt_of_lt_of_le (by decide : 5 < 9) hH9
  have h8H : 8 < H := Nat.lt_of_lt_of_le (by decide : 8 < 9) hH9
  have h8J : 8 < J := Nat.lt_trans h8H hHJ
  have h8K : 8 < K := by
    rw [hKJ]
    exact h8J
  have h8L : 8 < L := by
    rw [hLK]
    exact Nat.lt_trans h8K (Nat.lt_succ_self K)
  have h7K : 7 < K := Nat.lt_trans (by decide : 7 < 8) h8K
  obtain ⟨_hS3, _hSRange, _hB3, _hBL4, _hBL3, _hBConditional,
    hB4Raw, hBL5, _hBBack3, _hBBack4, _hBoundary, _hLo, _hHi⟩ := hOldPorts
  have hOut4 : nextColumns b H 4 = 12 :=
    (hBS 4 (Nat.lt_trans h4H hHJ)).trans hS4
  have hB4 : b 4 = 3 + 9 * carry b (H - 4) := by
    simpa only [hOut4, Nat.reduceSub] using hB4Raw
  have hUpper5 : carry b (H - 5 + 1) = carry b (H - 4) := by
    simpa only [Nat.reduceAdd] using congrArg (carry b) (back_succ_index H 4 h4H)
  have hEmit5 : nextColumns b H 5 = 3 + 8 :=
    (hBS 5 (Nat.lt_trans h5H hHJ)).trans hS5
  have hFive :=
    Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
      b H 5 3 8 (carry b (H - 4)) hb (by decide) h5H hGrowB
      (by decide) (by decide)
      (Nat.lt_succ_of_le
        (carry_bounded b H hb.2.2.1 (H - 4) (Nat.sub_le H 4)))
      hB4 hBL5 hUpper5 hEmit5
  have hB5 : b 5 = 8 + 9 * carry b (H - 5) := hFive.1
  have hBL6 : carry b 6 = carry b (H - 5) := hFive.2
  let v := nextColumns u L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hVB8Typed : carry v (L - 8) = 1 := hVB8
  have hUB9bit := carry_bounded u L hu.2.2.1 (L - 9) (Nat.sub_le L 9)
  have hVB9bit := carry_bounded v L hv.2.2.1 (L - 9) (Nat.sub_le L 9)
  have hUReverse8 : 1 = (u 8 + carry u (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB8] using
      (folded_carry_transition u L 8 h8L hu.2.2.2.1).2
  have hVReverse8 : 1 = (v 8 + carry v (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB8Typed] using
      (folded_carry_transition v L 8 h8L hv.2.2.2.1).2
  have hUL9 : carry u 9 = u 8 / 10 := by
    change (u 8 + carry u 8) / 10 = u 8 / 10
    rw [hUL8, Nat.add_zero]
  have hUV8 : v 8 + 10 * (u 8 / 10 + 1) =
      2 * u 8 + carry u (L - 9) := by
    have h := next_column_no_overflow u L 8 h8L hu.2.2.2.1 hcU
    change v 8 + 10 * (carry u 9 + carry u (L - 8)) =
      2 * u 8 + carry u 8 + carry u (L - 1 - 8) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL9, hUB8, hUL8, Nat.add_zero] using h
  have hU8Lower : 9 ≤ u 8 := by omega
  have hV8Lower : 9 ≤ v 8 := by omega
  have hGap : u 8 = 9 ∨ 14 ≤ u 8 := by
    by_cases hSmall : u 8 < 10
    · exact Or.inl (by omega)
    · right
      by_cases hHigh : 14 ≤ u 8
      · exact hHigh
      · have hQuotient : u 8 / 10 = 1 := by omega
        rw [hQuotient] at hUV8
        omega
  have hSBack8 : carry s (J - 8) =
      (s 8 + carry s (J - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition s J 8 h8J hs.2.2.2.1).2
  have hQBack8 : carry q (K - 8) =
      (q 8 + carry q (K - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 8 h8K hq.2.2.2.1).2
  have hSQ8 : q 8 =
      (s 8 + carry s 8) % 10 + (s 8 + carry s (J - 9)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (hMapS 8 h8K).symm.trans
        (folded_emission_no_overflow s J 8 h8J hs.2.2.2.1 hSFlat)
  have hQDelay8 : extended q K (K - 8) =
      (q 7 + carry q (K - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 7 h7K hq.2.2.2.1
  have hQU8 : u 8 =
      (q 8 + carry q 8) % 10 + (q 7 + carry q (K - 8)) % 10 := by
    simpa only [hQDelay8] using
      (hMapQ 8 h8L).symm.trans (folded_emission_overflow q K 8 h8K hQGrow)
  have hx := carry_bounded s J hs.2.2.1 (J - 9) (Nat.sub_le J 9)
  have hy := carry_bounded q K hq.2.2.1 (K - 8) (Nat.sub_le K 8)
  have hz := carry_bounded q K hq.2.2.1 (K - 9) (Nat.sub_le K 9)
  refine ⟨hH9, hB5, hBL6, ?_⟩
  rcases hRows with hFirst | hSecond | hThird
  · obtain ⟨hS6, _hQ6, _hSB7, hS7, hQ7, hSB8⟩ := hFirst
    have hOlder := two_saved_older_balances b s H J 2 1 hb hH9 hJH hGrowB hBS
      hB5 hBL6 (by decide) (by decide) (by decide) (by decide)
      hS6 hS7
    have hUpper : s 8 ≤ 11 := by
      simpa only [Nat.reduceAdd] using hOlder.2.2
    have hSL8 : carry s 8 = 0 := by
      change (s 7 + carry s 7) / 10 = 0
      rw [hS7, hSL7]
    have hQB7 : carry q (K - 7) = 0 := by omega
    have hQL8Zero : carry q 8 = 0 := hQL8.trans hQB7
    have hSelected := first_eighth_values
      (s 8) (q 8) (u 8) (carry s (J - 9))
      (carry q (K - 8)) (carry q (K - 9)) hUpper hx hy hz
      (by simpa only [hSB8] using hSBack8)
      (by simpa only [hSL8, Nat.add_zero] using hSQ8)
      (by simpa only [hQL8Zero, hQ7, Nat.add_zero] using hQU8)
      hQBack8 hGap
    exact Or.inl ⟨hS7, hOlder.1, hUpper, hSelected⟩
  · obtain ⟨hS6, _hQ6, _hSB7, hS7, hQ7, hSB8⟩ := hSecond
    have hOlder := two_saved_older_balances b s H J 2 6 hb hH9 hJH hGrowB hBS
      hB5 hBL6 (by decide) (by decide) (by decide) (by decide)
      hS6 hS7
    have hLower : 5 ≤ s 8 := by
      have h := hOlder.2.1
      omega
    have hUpper : s 8 ≤ 16 := by
      simpa only [Nat.reduceAdd] using hOlder.2.2
    have hSL8 : carry s 8 = 0 := by
      change (s 7 + carry s 7) / 10 = 0
      rw [hS7, hSL7]
    have hQB7 : carry q (K - 7) = 1 := by omega
    have hQL8One : carry q 8 = 1 := hQL8.trans hQB7
    have hSelected := second_eighth_values
      (s 8) (q 8) (u 8) (carry s (J - 9))
      (carry q (K - 8)) (carry q (K - 9)) hLower hx hy hz
      (by simpa only [hSB8] using hSBack8)
      (by simpa only [hSL8, Nat.add_zero] using hSQ8)
      (by simpa only [hQL8One, hQ7] using hQU8)
      hQBack8 hGap
    rcases hSelected with hFive | hRemaining
    · exact False.elim (older_five_eighth_impossible b s H J hb hs hH9 hJH hGrowB hBS
        hS0 hOlder.1.2.2.1 hOlder.1.2.2.2 hFive.1 hFive.2.2.2.1)
    · exact Or.inr (Or.inl ⟨hS7, hOlder.1, hLower, hUpper, hRemaining⟩)
  · obtain ⟨hS6, _hQ6, _hSB7, hS7, hQ7, hSB8⟩ := hThird
    have hOlder := two_saved_older_balances b s H J 6 7 hb hH9 hJH hGrowB hBS
      hB5 hBL6 (by decide) (by decide) (by decide) (by decide)
      hS6 hS7
    have hLower : 6 ≤ s 8 := by
      have h := hOlder.2.1
      omega
    have hUpper : s 8 ≤ 17 := by
      simpa only [Nat.reduceAdd] using hOlder.2.2
    have hSL8 : carry s 8 = 1 := by
      change (s 7 + carry s 7) / 10 = 1
      rw [hS7, hSL7]
    have hQB7 : carry q (K - 7) = 0 := by omega
    have hQL8Zero : carry q 8 = 0 := hQL8.trans hQB7
    have hSelected := third_eighth_values
      (s 8) (q 8) (u 8) (carry s (J - 9))
      (carry q (K - 8)) (carry q (K - 9)) hUpper hx hy hz
      (by simpa only [hSB8] using hSBack8)
      (by simpa only [hSL8] using hSQ8)
      (by simpa only [hQL8Zero, hQ7, Nat.add_zero] using hQU8)
      hQBack8 hGap
    exact Or.inr (Or.inr ⟨hS7, hOlder.1, hLower, hUpper, hSelected⟩)

#print axioms physical_ten_one_six_ten_eighth_ancestors
end P196.Direct196Nongrowth.Earlier000TenOneSixTenEighthAncestors
