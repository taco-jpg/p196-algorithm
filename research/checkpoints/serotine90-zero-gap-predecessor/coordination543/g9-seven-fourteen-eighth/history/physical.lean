import P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
import P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
Continue the SAME S7=14 ancestor arm. The original opposite-nine theorem
excludes only the maximal-output reverse-one row; both other rows survive.
All original B/S/Q/U maps and the complete prior ports remain retained. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
open P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar
open P196.Direct196Nongrowth.GrowingZeroLowNineTail
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def SevenFourteenEighthPorts
    (b s q u : Nat → Nat) (H J K : Nat) : Prop :=
  u 8 = 9 ∧
  ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
   (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) ∧
  carry q 9 = carry q (K - 8) ∧ 7 ≤ u 9 ∧
  (s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
    carry b 9 = carry b (H - 8)) ∧
  (s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
    carry b (H - 8) = 1 ∧ carry b (H - 9) = 1)

theorem physical_seven_fourteen_eighth_ports
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hJH : J = H + 1) (hHistory : AncestorHistory s q u J K L)
    (hcB : carry b H = 1)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hPorts : NineSevenTwelveSuccessorPorts b s q u H J K L) :
    NineSevenTwelveSuccessorPorts b s q u H J K L ∧
      (s 7 = 14 → SevenFourteenEighthPorts b s q u H J K) := by
  refine ⟨hPorts, ?_⟩
  intro hS14
  obtain ⟨hH9, _hU7, _hV7, _hR7, hUB8, _hVB8, _hRB8,
    hQL8Old, hRows7, hB7Old, hBL8⟩ := hPorts
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  have hcQ : carry q K = 1 := hQ.1
  have hcS : carry s J = 0 := hS.1
  have hJ10 : 10 ≤ J := by
    rw [hJH]
    exact Nat.succ_le_succ hH9
  have hK10 : 10 ≤ K := by
    rw [hKJ]
    exact hJ10
  have hL11 : 11 ≤ L := by
    rw [hLK]
    exact Nat.succ_le_succ hK10
  have h8H : 8 < H := Nat.lt_of_lt_of_le (by decide : 8 < 9) hH9
  have h7H : 7 < H := Nat.lt_trans (by decide : 7 < 8) h8H
  have h9J : 9 < J := Nat.lt_of_lt_of_le (by decide : 9 < 10) hJ10
  have h8J : 8 < J := Nat.lt_trans (by decide : 8 < 9) h9J
  have h7J : 7 < J := Nat.lt_trans (by decide : 7 < 8) h8J
  have h9K : 9 < K := Nat.lt_of_lt_of_le (by decide : 9 < 10) hK10
  have h8K : 8 < K := Nat.lt_trans (by decide : 8 < 9) h9K
  have h7K : 7 < K := Nat.lt_trans (by decide : 7 < 8) h8K
  have h9L : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 11) hL11
  have h8L : 8 < L := Nat.lt_trans (by decide : 8 < 9) h9L
  have hSeed7 : q 7 = 10 ∧ carry q (K - 7) = 1 ∧
      carry s (J - 8) = 1 := by
    rcases hRows7 with hLow | hHigh
    · have hTen : s 7 = 10 := hLow.2.1
      omega
    · exact ⟨hHigh.1, hHigh.2.2.1, hHigh.2.2.2⟩
  have hQL8 : carry q 8 = 1 := hQL8Old.trans hSeed7.2.1
  have hSL7Bit := carry_bounded s J hs.2.2.1 7 (Nat.le_of_lt h7J)
  have hSL8Div : (14 + carry s 7) / 10 = 1 := by omega
  have hSL8 : carry s 8 = 1 := by
    simpa only [Nat.reduceAdd, hS14, hSL8Div] using
      (folded_carry_transition s J 7 h7J hs.2.2.2.1).1
  have hSReverse8 : 1 = (s 8 + carry s (J - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSeed7.2.2] using
      (folded_carry_transition s J 8 h8J hs.2.2.2.1).2
  have hQReverse8 : carry q (K - 8) =
      (q 8 + carry q (K - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 8 h8K hq.2.2.2.1).2
  have hSQ8 : q 8 =
      (s 8 + 1) % 10 + (s 8 + carry s (J - 9)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSL8, hSQ 8 h8K] using
      folded_emission_no_overflow s J 8 h8J hs.2.2.2.1 hcS
  have hDelay8 : extended q K (K - 8) = (10 + carry q (K - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSeed7.1] using
      folded_delay_update q K 7 h7K hq.2.2.2.1
  have hQU8 : u 8 = (q 8 + 1) % 10 + (10 + carry q (K - 8)) % 10 := by
    simpa only [hQU 8 h8L, hQL8, hDelay8] using
      folded_emission_overflow q K 8 h8K hcQ
  have hUReverse8 : 1 = (u 8 + carry u (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB8] using
      (folded_carry_transition u L 8 h8L hu.2.2.2.1).2
  have hUB9Bit := carry_bounded u L hu.2.2.1 (L - 9) (Nat.sub_le L 9)
  have hU8Lower : 9 ≤ u 8 := by omega
  have hQB8Bit := carry_bounded q K hq.2.2.1 (K - 8) (Nat.sub_le K 8)
  have hRows8 := fourteen_eighth_rows (s 8) (q 8) (u 8)
    (carry q (K - 8)) (carry s (J - 9)) (carry q (K - 9))
    (hs.2.2.1 8 h8J) (hq.2.2.1 8 h8K) hQB8Bit
    (carry_bounded s J hs.2.2.1 (J - 9) (Nat.sub_le J 9))
    (carry_bounded q K hq.2.2.1 (K - 9) (Nat.sub_le K 9))
    hU8Lower hSReverse8 hQReverse8 hSQ8 hQU8

  have hB7 : b 7 = 8 + 9 * carry b (H - 7) := by
    simpa only [hS14, Nat.reduceSub] using hB7Old
  have hBDelay8 : extended b H (H - 8) =
      (8 + 9 * carry b (H - 7) + carry b (H - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hB7] using
      folded_delay_update b H 7 h7H hb.2.2.2.1
  have hBReverse8 : carry b (H - 8) =
      (b 8 + carry b (H - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition b H 8 h8H hb.2.2.2.1).2
  have hMax : s 8 = 18 → b 7 = 8 ∧ b 8 = 9 ∧ carry b 9 = 0 ∧
      carry b (H - 8) = 1 ∧ carry b (H - 9) = 1 := by
    intro hS18
    have hEmit : 18 = (b 8 + carry b (H - 7)) % 10 +
        (8 + 9 * carry b (H - 7) + carry b (H - 8)) % 10 := by
      simpa only [hBS 8 h8J, hS18, hBL8, hBDelay8] using
        folded_emission_overflow b H 8 h8H hcB
    obtain ⟨hB8, hP0, hBack8, hBack9, hLowQuot⟩ :=
      eight_emits_eighteen_nine_seed (b 8) (carry b (H - 7))
        (carry b (H - 8)) (carry b (H - 9)) (hb.2.2.1 8 h8H)
        (carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7))
        (carry_bounded b H hb.2.2.1 (H - 8) (Nat.sub_le H 8))
        (carry_bounded b H hb.2.2.1 (H - 9) (Nat.sub_le H 9))
        hBReverse8 hEmit
    have hB7Eight : b 7 = 8 := by
      simpa only [hP0, Nat.mul_zero, Nat.add_zero] using hB7
    have hLow9 : carry b 9 = 0 := by
      change (b 8 + carry b 8) / 10 = 0
      rw [hBL8]
      exact hLowQuot
    exact ⟨hB7Eight, hB8, hLow9, hBack8, hBack9⟩
  have hMaxBack : s 8 = 18 → carry s (J - 9) = 0 := by
    intro hS18
    have hM := hMax hS18
    exact growing_zero_low_nine_output_reverse_zero b s H J 8 hb hs hJH h8H
      hcB hBS hM.2.1 hM.2.2.1 hM.2.2.2.2
  have hReduced : u 8 = 9 ∧
      ((s 8 = 13 ∧ q 8 = 8 ∧ carry q (K - 8) = 0 ∧ carry s (J - 9) = 1) ∨
       (s 8 = 18 ∧ q 8 = 17 ∧ carry q (K - 8) = 1 ∧ carry s (J - 9) = 0)) := by
    rcases hRows8 with h13 | h17 | h18
    · exact ⟨h13.2.2.1, Or.inl ⟨h13.1, h13.2.1, h13.2.2.2.1, h13.2.2.2.2⟩⟩
    · exact ⟨h17.2.2.1, Or.inr ⟨h17.1, h17.2.1, h17.2.2.2.1, h17.2.2.2.2⟩⟩
    · have hZero : carry s (J - 9) = 0 := hMaxBack h18.1
      have hOne : carry s (J - 9) = 1 := h18.2.2.2.2
      exact False.elim (Nat.zero_ne_one (hZero.symm.trans hOne))
  have hQ8 : q 8 = 8 + 9 * carry q (K - 8) := by
    rcases hReduced.2 with h13 | h18
    · simpa only [h13.2.2.1, Nat.mul_zero, Nat.add_zero] using h13.2.1
    · simpa only [h18.2.2.1, Nat.mul_one, Nat.reduceAdd] using h18.2.1
  have hQL9Div : (8 + 9 * carry q (K - 8) + 1) / 10 = carry q (K - 8) := by omega
  have hQL9 : carry q 9 = carry q (K - 8) := by
    simpa only [Nat.reduceAdd, hQ8, hQL8, hQL9Div] using
      (folded_carry_transition q K 8 h8K hq.2.2.2.1).1
  have hPrev9 : q (9 - 1) = 8 + 9 * carry q (K - 8) := by
    simpa only [Nat.reduceSub] using hQ8
  have hUpper9 : carry q (K - 9 + 1) = carry q (K - 8) := by
    rw [show K - 9 + 1 = K - 8 by omega]
  have hBound9 := Actual196TwoFourteenPZeroAOne.actual_growing_output_bound
    q K 9 8 (carry q (K - 8)) (u 9) hq (by decide) h9K hcQ
    (Nat.lt_succ_of_le hQB8Bit) hPrev9 hQL9 hUpper9 (hQU 9 h9L)
  have hU9 : 7 ≤ u 9 := Nat.le_of_succ_le_succ hBound9.1
  have hInterior : s 8 = 13 → b 8 = 5 + 9 * carry b (H - 8) ∧
      carry b 9 = carry b (H - 8) := by
    intro hS13
    have hPBit := carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7)
    have hPrev8 : b (8 - 1) = 8 + 9 * carry b (H - 7) := by
      simpa only [Nat.reduceSub] using hB7
    have hUpper8 : carry b (H - 8 + 1) = carry b (H - 7) := by
      rw [show H - 8 + 1 = H - 7 by omega]
    have hOut8 : nextColumns b H 8 = 8 + 5 := by
      simpa only [hS13, Nat.reduceAdd] using hBS 8 h8J
    exact growing_actual_interior_balance b H 8 8 5 (carry b (H - 7))
      hb (by decide) h8H hcB (by decide) (by decide)
      (Nat.lt_succ_of_le hPBit) hPrev8 hBL8 hUpper8 hOut8
  exact ⟨hReduced.1, hReduced.2, hQL9, hU9, hInterior, hMax⟩

#print axioms physical_seven_fourteen_eighth_ports
end P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthPhysical
