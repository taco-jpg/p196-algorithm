import P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar
import P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
import P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
import P196.Actual196TwoFourteenPZeroAOneGrowing

/-! SOURCE_ONLY_UNCOMPILED.
The original Q→U index7 nine seed excludes the lower U7=2 arm.
Both remaining S7=10/14 rows and the SAME B correlations are retained. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000GeneralGrowingNineTail
open P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NineSevenTwelveSuccessorPorts
    (b s q u : Nat → Nat) (H J K L : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  9 ≤ H ∧ u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
  carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 ∧
  carry q 8 = carry q (K - 7) ∧
  SevenTwelveSuccessorRows (q 7) (s 7) (carry q (K - 7)) (carry s (J - 8)) ∧
  b 7 = (s 7 - 6) + 9 * carry b (H - 7) ∧
  carry b 8 = carry b (H - 7)

theorem physical_seven_twelve_fifteen_successors
    (b s q u : Nat → Nat) (H J K L : Nat)
    (hb : Admissible H b) (hs : Admissible J s)
    (hq : Admissible K q) (hu : Admissible L u)
    (hH : 8 ≤ H) (hJH : J = H + 1)
    (hHistory : AncestorHistory s q u J K L)
    (hB0 : b 0 = 14) (hcB : carry b H = 1)
    (hcU : carry u L = 0) (hcV : carry (nextColumns u L) L = 0)
    (hBS : ∀ i, i < J → nextColumns b H i = s i)
    (hB6 : b 6 = 6 + 9 * carry b (H - 6))
    (hBL7 : carry b 7 = carry b (H - 6))
    (hS6 : s 6 = 15) (hSB7 : carry s (J - 7) = 1)
    (hQ6 : q 6 = 12) (hQL7 : carry q 7 = 1)
    (hQB6 : carry q (K - 6) = 1)
    (hU6 : u 6 = 7)
    (hV6 : nextColumns u L 6 = 14)
    (hUB7 : carry u (L - 7) = 0)
    (hVB7 : carry (nextColumns u L) (L - 7) = 0)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0) :
    NineSevenTwelveSuccessorPorts b s q u H J K L := by
  obtain ⟨_hK3, _hJ3, hLK, hKJ, hQU, hSQ, _hWidth, _hTwo, hQ, hS⟩ :=
    hHistory
  have hcQ : carry q K = 1 := hQ.1
  have hcS : carry s J = 0 := hS.1
  have hQ0 : q 0 = 10 := hQ.2.2.1
  have hQHead : q 0 ≠ 9 := by
    intro hNine
    omega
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
  have h7J : 7 < J := Nat.lt_of_lt_of_le (by decide : 7 < 9) hJ9
  have h6J : 6 < J := Nat.lt_trans (by decide : 6 < 7) h7J
  have h7K : 7 < K := Nat.lt_of_lt_of_le (by decide : 7 < 9) hK9
  have h6K : 6 < K := Nat.lt_trans (by decide : 6 < 7) h7K
  have h7L : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 10) hL10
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
  have hDelay7 : extended q K (K - 7) = (12 + carry q (K - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ6] using
      folded_delay_update q K 6 h6K hq.2.2.2.1
  have hDelayMod : (12 + carry q (K - 7)) % 10 = 2 + carry q (K - 7) := by omega
  have hU7Emit : u 7 = (q 7 + 1) % 10 + (2 + carry q (K - 7)) := by
    simpa only [hQU 7 h7L, hQL7, hDelay7, hDelayMod] using
      folded_emission_overflow q K 7 h7K hcQ
  have hU7Lower : 2 ≤ u 7 := by
    rw [hU7Emit]
    exact Nat.le_trans (Nat.le_add_right 2 (carry q (K - 7)))
      (Nat.le_add_left (2 + carry q (K - 7)) ((q 7 + 1) % 10))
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
  have hChoices := zero_reverse_lower_two (u 7) (v 7) (r 7)
    (carry u (L - 8)) (carry v (L - 8)) (carry r (L - 8))
    (carry_bounded u L hu.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded v L hv.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded r L hr.2.2.1 (L - 8) (Nat.sub_le L 8))
    hU7Lower hA7 hB7 hC7 hUV7 hVR7
  have hHigh : u 7 = 4 ∧ v 7 = 9 ∧ r 7 = 9 ∧
      carry u (L - 8) = 1 ∧ carry v (L - 8) = 0 ∧ carry r (L - 8) = 0 := by
    rcases hChoices with hLow | hHigh
    · obtain ⟨hU2, _hV4, _hR9, hUB8Zero, _hVB8Zero, _hRB8Zero⟩ := hLow
      have hQReverse7 : carry q (K - 7) = (q 7 + carry q (K - 8)) / 10 := by
        simpa only [Nat.sub_sub, Nat.reduceAdd] using
          (folded_carry_transition q K 7 h7K hq.2.2.2.1).2
      have hOutput2 : 2 = (q 7 + 1) % 10 + (12 + carry q (K - 7)) % 10 := by
        simpa only [hQU 7 h7L, hU2, hQL7, hDelay7] using
          folded_emission_overflow q K 7 h7K hcQ
      obtain ⟨hQ9, _hQB7Zero, hQB8Zero, hQL8Quot⟩ :=
        twelve_emits_two_nine_seed (q 7) (carry q (K - 7)) (carry q (K - 8))
          hQBack7Bit hQReverse7 hOutput2
      have hQL8 : carry q 8 = 1 := by
        simpa only [Nat.reduceAdd, hQL7, hQL8Quot] using
          (folded_carry_transition q K 7 h7K hq.2.2.2.1).1
      exact False.elim (growing_nine_tail_from_index q u K L 7 hq hu hLK h7K
        hcQ hQU hQHead hQ9 hQL8 hQB8Zero hUB8Zero)
    · exact hHigh
  obtain ⟨hU7, hV7, hR7, hUB8, hVB8, hRB8⟩ := hHigh

  have hQUpper7 : carry q (K - 7 + 1) = 1 := by
    rw [show K - 7 + 1 = K - 6 by omega]
    exact hQB6
  have hQPrev7 : q (7 - 1) = 3 + 9 * 1 := by
    simpa only [Nat.reduceSub, Nat.mul_one, Nat.reduceAdd] using hQ6
  have hQOut7 : nextColumns q K 7 = 3 + 1 := by
    rw [hQU 7 h7L, hU7]
  have hQBalance := growing_actual_interior_balance q K 7 3 1 1
    hq (by decide) h7K hcQ (by decide) (by decide) (by decide)
    hQPrev7 hQL7 hQUpper7 hQOut7
  have hSL6Bit := carry_bounded s J hs.2.2.1 6 (Nat.le_of_lt h6J)
  have hDiv15 : ∀ c : Nat, c ≤ 1 → (15 + c) / 10 = 1 := by
    intro c hc
    omega
  have hSL7Div : (15 + carry s 6) / 10 = 1 := hDiv15 _ hSL6Bit
  have hSL7 : carry s 7 = 1 := by
    simpa only [Nat.reduceAdd, hS6, hSL7Div] using
      (folded_carry_transition s J 6 h6J hs.2.2.2.1).1
  have hSReverse7 : 1 = (s 7 + carry s (J - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSB7] using
      (folded_carry_transition s J 7 h7J hs.2.2.2.1).2
  have hSQ7 : q 7 = (s 7 + 1) % 10 + (s 7 + carry s (J - 8)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hSQ 7 h7K, hSL7] using
      folded_emission_no_overflow s J 7 h7J hs.2.2.2.1 hcS
  have hRows := fifteen_flat_one_ten_sources (s 7) (q 7)
    (carry q (K - 7)) (carry s (J - 8)) (hs.2.2.1 7 h7J) hQBack7Bit
    (carry_bounded s J hs.2.2.1 (J - 8) (Nat.sub_le J 8))
    hSReverse7 hQBalance.1 hSQ7
  have hS7Cases : s 7 = 10 ∨ s 7 = 14 := by
    rcases hRows with hLow | hHigh
    · exact Or.inl hLow.2.1
    · exact Or.inr hHigh.2.1
  have hS7Bounds : 10 ≤ s 7 ∧ s 7 ≤ 14 := by
    rcases hS7Cases with hTen | hFourteen <;> constructor <;> omega
  have hDiffLower : 1 ≤ s 7 - 6 := by omega
  have hDiffUpper : s 7 - 6 ≤ 8 := by omega
  have hB6Bit := carry_bounded b H hb.2.2.1 (H - 6) (Nat.sub_le H 6)
  have hB6Lt : carry b (H - 6) < 2 := Nat.lt_succ_of_le hB6Bit
  have hBPrev7 : b (7 - 1) = 6 + 9 * carry b (H - 6) := by
    simpa only [Nat.reduceSub] using hB6
  have hBUpper7 : carry b (H - 7 + 1) = carry b (H - 6) := by
    rw [show H - 7 + 1 = H - 6 by omega]
  have hBOut7 : nextColumns b H 7 = 6 + (s 7 - 6) := by
    rw [hBS 7 h7J]
    omega
  have hBBalance := growing_actual_interior_balance b H 7 6 (s 7 - 6)
    (carry b (H - 6)) hb (by decide) h7H hcB hDiffLower hDiffUpper
    hB6Lt hBPrev7 hBL7 hBUpper7 hBOut7
  have hB7Bit := carry_bounded b H hb.2.2.1 (H - 7) (Nat.sub_le H 7)
  have hHne8 : H ≠ 8 := by
    intro hEq
    have hMirror : b 7 = 14 := by
      simpa only [hEq, Nat.reduceSub, hB0] using hb.2.2.2.1 7 h7H
    have hWrong : 14 = (s 7 - 6) + 9 * carry b (H - 7) :=
      hMirror.symm.trans hBBalance.1
    rcases hS7Cases with hTen | hFourteen
    · rw [hTen] at hWrong
      omega
    · rw [hFourteen] at hWrong
      omega
  have hH9 : 9 ≤ H := by omega
  exact ⟨hH9, hU7, hV7, hR7, hUB8, hVB8, hRB8, hQBalance.2,
    hRows, hBBalance.1, hBBalance.2⟩

#print axioms physical_seven_twelve_fifteen_successors
end P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorPhysical
