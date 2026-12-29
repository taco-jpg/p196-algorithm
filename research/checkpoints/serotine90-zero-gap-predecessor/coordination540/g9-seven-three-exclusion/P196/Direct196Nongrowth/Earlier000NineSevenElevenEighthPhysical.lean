import P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar
import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
import P196.Actual196TwoFourteenPZeroAOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The original SAME B/S/Q/U history excludes only the U6/Q6/S6=7/3/11 arm.
The H=8 reflection boundary is discharged before the active B-index8 bound.
Both generic growing interfaces below are existing accepted public theorems. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar
open Actual196FourteenSourceNineReturnSlice Actual196TwoFourteenPZeroAOne

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_seven_three_eleven_impossible
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : AncestorHistory s q u J K L)
    (hB0 : b 0 = 14) (hcB : carry b H = 1)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hB6 : b 6 = 2 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 11) (hSB7 : carry s (J - 7) = 0)
    (hQ6 : q 6 = 3) (hQL7 : carry q 7 = 0)
    (hQB6 : carry q (K - 6) = 0)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    False := by
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  have hcQ : carry q K = 1 := hQ.1
  have hcS : carry s J = 0 := hS.1
  have hJ9 : 9 ≤ J := by
    rw [hJH]
    exact Nat.succ_le_succ hH
  have hK9 : 9 ≤ K := by
    rw [hKJ]
    exact hJ9
  have hL10 : 10 ≤ L := by
    rw [hLK]
    exact Nat.succ_le_succ hK9
  have h7H : 7 < H := Nat.lt_of_lt_of_le (by decide : 7 < 8) hH
  have h8J : 8 < J := Nat.lt_of_lt_of_le (by decide : 8 < 9) hJ9
  have h7J : 7 < J := Nat.lt_trans (by decide : 7 < 8) h8J
  have h6J : 6 < J := Nat.lt_trans (by decide : 6 < 7) h7J
  have h8K : 8 < K := Nat.lt_of_lt_of_le (by decide : 8 < 9) hK9
  have h7K : 7 < K := Nat.lt_trans (by decide : 7 < 8) h8K
  have h6K : 6 < K := Nat.lt_trans (by decide : 6 < 7) h7K
  have h8L : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 10) hL10
  have h7L : 7 < L := Nat.lt_trans (by decide : 7 < 8) h8L
  have h6L : 6 < L := Nat.lt_trans (by decide : 6 < 7) h7L
  let v := nextColumns u L
  let r := nextColumns v L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hVFlat : carry v L = 0 := hcV
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have hV6Named : v 6 = 14 := hV6
  have hVBack7 : carry v (L - 7) = 0 := hVB7
  have hRBack7 : carry r (L - 7) = 0 := hRB7

  have hQBack7Bit := carry_bounded q K hq.2.2.1 (K - 7) (Nat.sub_le K 7)
  have hDelay7 : extended q K (K - 7) = (3 + carry q (K - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ6] using
      folded_delay_update q K 6 h6K hq.2.2.2.1
  have hDelaySmall : 3 + carry q (K - 7) < 10 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hQBack7Bit 3) (by decide : 3 + 1 < 10)
  have hDelayMod : (3 + carry q (K - 7)) % 10 = 3 + carry q (K - 7) :=
    Nat.mod_eq_of_lt hDelaySmall
  have hU7Emit : u 7 = q 7 % 10 + (3 + carry q (K - 7)) := by
    simpa only [hQU 7 h7L, hQL7, Nat.add_zero, hDelay7, hDelayMod] using
      folded_emission_overflow q K 7 h7K hcQ
  have hU7Lower : 3 ≤ u 7 := by
    rw [hU7Emit]
    exact Nat.le_trans (Nat.le_add_right 3 (carry q (K - 7)))
      (Nat.le_add_left (3 + carry q (K - 7)) (q 7 % 10))
  have hUL6Bit := carry_bounded u L hu.2.2.1 6 (Nat.le_of_lt h6L)
  have hUL7Div : (7 + carry u 6) / 10 = 0 :=
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left hUL6Bit 7) (by decide : 7 + 1 < 10))
  have hUL7 : carry u 7 = 0 := by
    simpa only [Nat.reduceAdd, hU6, hUL7Div] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).1
  have hVL6Bit := carry_bounded v L hv.2.2.1 6 (Nat.le_of_lt h6L)
  have hDiv14 : ∀ c : Nat, c ≤ 1 → (14 + c) / 10 = 1 := by
    intro c hc
    omega
  have hVL7Div : (14 + carry v 6) / 10 = 1 := hDiv14 _ hVL6Bit
  have hVL7 : carry v 7 = 1 := by
    simpa only [Nat.reduceAdd, hV6Named, hVL7Div] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).1
  have hA7 : 0 = (u 7 + carry u (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB7] using
      (folded_carry_transition u L 7 h7L hu.2.2.2.1).2
  have hB7 : 0 = (v 7 + carry v (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack7] using
      (folded_carry_transition v L 7 h7L hv.2.2.2.1).2
  have hC7 : 0 = (r 7 + carry r (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack7] using
      (folded_carry_transition r L 7 h7L hr.2.2.2.1).2
  have hUV7 : v 7 = u 7 % 10 + (u 7 + carry u (L - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL7, Nat.add_zero] using
      folded_emission_no_overflow u L 7 h7L hu.2.2.2.1 hcU
  have hVR7 : r 7 = (v 7 + 1) % 10 + (v 7 + carry v (L - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL7] using
      folded_emission_no_overflow v L 7 h7L hv.2.2.2.1 hVFlat
  obtain ⟨hU7, _hV7, _hR7, hUB8, _hVB8, _hRB8⟩ :=
    zero_reverse_lower_three (u 7) (v 7) (r 7)
      (carry u (L - 8)) (carry v (L - 8)) (carry r (L - 8))
      (carry_bounded u L hu.2.2.1 (L - 8) (Nat.sub_le L 8))
      (carry_bounded v L hv.2.2.1 (L - 8) (Nat.sub_le L 8))
      (carry_bounded r L hr.2.2.1 (L - 8) (Nat.sub_le L 8))
      hU7Lower hA7 hB7 hC7 hUV7 hVR7

  have hQUpper7 : carry q (K - 7 + 1) = 0 := by
    rw [show K - 7 + 1 = K - 6 by omega]
    exact hQB6
  have hQPrev7 : q (7 - 1) = 3 + 9 * 0 := by
    simpa only [Nat.reduceSub, Nat.mul_zero, Nat.add_zero] using hQ6
  have hQOut7 : nextColumns q K 7 = 3 + 1 := by
    rw [hQU 7 h7L, hU7]
  have hQBalance := growing_actual_interior_balance q K 7 3 1 0
    hq (by decide) h7K hcQ (by decide) (by decide) (by decide)
    hQPrev7 hQL7 hQUpper7 hQOut7
  have hB6Bit := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hB6Lt : carry b (H - 6) < 2 := Nat.lt_succ_of_le hB6Bit
  have hBUpper7 : carry b (H - 7 + 1) = carry b (H - 6) := by
    rw [show H - 7 + 1 = H - 6 by omega]
  have hBPrev7 : b (7 - 1) = 2 + 9 * carry b (H - 6) := by
    simpa only [Nat.reduceSub] using hB6
  have hS7Bound := actual_growing_output_bound b H 7 2
    (carry b (H - 6)) (s 7) hb (by decide) h7H hcB hB6Lt
    hBPrev7 hBL7 hBUpper7 (hBS 7 h7J)
  have hS7Lower : 1 ≤ s 7 := Nat.le_of_succ_le_succ hS7Bound.1
  have hSL6Bit := carry_bounded s J hs.2.2.1 6 (Nat.le_of_lt h6J)
  have hDiv11 : ∀ c : Nat, c ≤ 1 → (11 + c) / 10 = 1 := by
    intro c hc
    omega
  have hSL7Div : (11 + carry s 6) / 10 = 1 := hDiv11 _ hSL6Bit
  have hSL7 : carry s 7 = 1 := by
    simpa only [Nat.reduceAdd, hS6, hSL7Div] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).1
  have hSBack7 : 0 = (s 7 + carry s (J - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSB7] using
      (folded_carry_transition s J 7 h7J hs.2.2.2.1).2
  have hSQ7 : q 7 = (s 7 + 1) % 10 + (s 7 + carry s (J - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSQ 7 h7K, hSL7] using
      folded_emission_no_overflow s J 7 h7J hs.2.2.2.1 hcS
  obtain ⟨hS7, hQ7, hQB7, hSB8⟩ :=
    eleven_flat_four_source (s 7) (q 7) (carry q (K - 7)) (carry s (J - 8))
      hS7Lower hQBack7Bit
      (carry_bounded s J hs.2.2.1 (J - 8) (Nat.sub_le J 8))
      hSBack7 hQBalance.1 hSQ7
  have hQL8 : carry q 8 = 1 := hQBalance.2.trans hQB7
  have hBOut7 : nextColumns b H 7 = 2 + 2 := by
    rw [hBS 7 h7J, hS7]
  have hBBalance := growing_actual_interior_balance b H 7 2 2
    (carry b (H - 6)) hb (by decide) h7H hcB (by decide) (by decide)
    hB6Lt hBPrev7 hBL7 hBUpper7 hBOut7
  have hB7Eq : b 7 = 2 + 9 * carry b (H - 7) := hBBalance.1
  have hB7Bit := carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7)
  have hHne8 : H ≠ 8 := by
    intro hEq
    have hMirror : b 7 = 14 := by
      simpa only [hEq, Nat.reduceSub, hB0] using hb.2.2.2.1 7 h7H
    have hWrong : 14 = 2 + 9 * carry b (H - 7) := hMirror.symm.trans hB7Eq
    have hImpossible : ∀ z : Nat, z ≤ 1 → 14 ≠ 2 + 9 * z := by
      intro z hz
      omega
    exact hImpossible _ hB7Bit hWrong
  have hH9 : 9 ≤ H := by omega
  have h8H : 8 < H := Nat.lt_of_lt_of_le (by decide : 8 < 9) hH9
  have hB7Lt : carry b (H - 7) < 2 := Nat.lt_succ_of_le hB7Bit
  have hBUpper8 : carry b (H - 8 + 1) = carry b (H - 7) := by
    rw [show H - 8 + 1 = H - 7 by omega]
  have hBPrev8 : b (8 - 1) = 2 + 9 * carry b (H - 7) := by
    simpa only [Nat.reduceSub] using hB7Eq
  have hS8Bounds := actual_growing_output_bound b H 8 2
    (carry b (H - 7)) (s 8) hb (by decide) h8H hcB hB7Lt
    hBPrev8 hBBalance.2 hBUpper8 (hBS 8 h8J)
  have hS8Upper : s 8 ≤ 12 := hS8Bounds.2
  have hSL8 : carry s 8 = 0 := by
    simpa only [Nat.reduceAdd, hS7, hSL7, Nat.reduceDiv] using
      (folded_carry_transition s J 7 h7J hs.2.2.2.1).1
  have hSReverse8 : 1 = (s 8 + carry s (J - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSB8] using
      (folded_carry_transition s J 8 h8J hs.2.2.2.1).2
  have hSQ8 : q 8 = s 8 % 10 + (s 8 + carry s (J - 9)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSQ 8 h8K, hSL8, Nat.add_zero] using
      folded_emission_no_overflow s J 8 h8J hs.2.2.2.1 hcS
  have hDelay8 : extended q K (K - 8) = (10 + carry q (K - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ7] using
      folded_delay_update q K 7 h7K hq.2.2.2.1
  have hQU8 : u 8 = (q 8 + 1) % 10 + (10 + carry q (K - 8)) % 10 := by
    simpa only [hQU 8 h8L, hQL8, hDelay8] using
      folded_emission_overflow q K 8 h8K hcQ
  have hUReverse8 : 1 = (u 8 + carry u (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB8] using
      (folded_carry_transition u L 8 h8L hu.2.2.2.1).2
  have hUBit9 := carry_bounded u L hu.2.2.1 (L - 9) (Nat.sub_le L 9)
  have hReverseLower : ∀ a z : Nat, z ≤ 1 → 1 = (a + z) / 10 → 9 ≤ a := by
    intro a z hz hReverse
    omega
  have hU8Lower : 9 ≤ u 8 := hReverseLower _ _ hUBit9 hUReverse8
  exact small_high_flat_to_ten_growing_impossible (s 8) (q 8) (u 8)
    (carry s (J - 9)) (carry q (K - 8)) hS8Upper
    (carry_bounded s J hs.2.2.1 (J - 9) (Nat.sub_le J 9))
    (carry_bounded q K hq.2.2.1 (K - 8) (Nat.sub_le K 8))
    hSReverse8 hSQ8 hQU8 hU8Lower

#print axioms physical_seven_three_eleven_impossible
end P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthPhysical
