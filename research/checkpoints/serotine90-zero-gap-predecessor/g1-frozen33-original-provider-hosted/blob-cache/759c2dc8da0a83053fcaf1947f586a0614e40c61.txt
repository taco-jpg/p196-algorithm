import P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction
import P196.Direct196Nongrowth.GrowingZeroLowNineTail

/-! SOURCE_ONLY_UNCOMPILED.
For the SAME retained U4=10 ancestry, U5<=17. The equality17 case
forces Q5=9, ordinaryQ6=0 and reverseQ6=1, so the existing dual-nine
theorem forces reverseU6=0 at the original Q start5.
The complete supplied ancestor history and fifth contract are retained. -/
namespace P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.GrowingZeroLowNineTail

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem seven_window_core
    (a y v : Nat) (ha : a ≤ 18) (hy : y ≤ 1)
    (hEq : v = a % 10 + (7 + y) % 10) :
    v ≤ 17 ∧ (v = 17 → a = 9 ∧ y = 1) := by
  have hDigit : a % 10 ≤ 9 := by omega
  have hRem : (7 + y) % 10 = 7 + y := Nat.mod_eq_of_lt (by omega)
  rw [hRem] at hEq
  refine ⟨by omega, ?_⟩
  intro h17
  have hMod : a % 10 = 9 := by omega
  exact ⟨by omega, by omega⟩

private theorem sixteen_upper_core
    (a y v : Nat) (hy : y ≤ 1)
    (hEq : v = (a + 1) % 10 + (16 + y) % 10) : v ≤ 16 := by
  have hDigit : (a + 1) % 10 ≤ 9 := by omega
  have hRem : (16 + y) % 10 = 6 + y := by omega
  rw [hRem] at hEq
  omega

theorem ten_ancestor_sixth_digit_window
    (q s x y z low v a : Nat)
    (hCases : TenElevenAncestorCases 10 q s x y z low)
    (hy : y ≤ 1) (ha : a ≤ 18)
    (hEq : v = (a + low) % 10 + (q + y) % 10) :
    v ≤ 17 ∧ (v = 17 → q = 7 ∧ low = 0 ∧ a = 9 ∧ y = 1) := by
  rcases hCases with ⟨hNine, _⟩ | ⟨_, hTen⟩ | ⟨hEleven, _⟩ |
    ⟨hTwelve, _⟩ | ⟨hThirteen, _⟩
  · cases hNine
  · rcases hTen with ⟨hQ, _hS, _hX, _hZ, hLow⟩ |
      ⟨hQ, _hS, _hX, _hZ, hLow⟩
    · have hEmit : v = a % 10 + (7 + y) % 10 := by
        simpa only [hQ, hLow, Nat.add_zero] using hEq
      have hWindow := seven_window_core a y v ha hy hEmit
      refine ⟨hWindow.1, ?_⟩
      intro h17
      obtain ⟨hA, hY⟩ := hWindow.2 h17
      exact ⟨hQ, hLow, hA, hY⟩
    · have hEmit : v = (a + 1) % 10 + (16 + y) % 10 := by
        simpa only [hQ, hLow] using hEq
      have hV := sixteen_upper_core a y v hy hEmit
      exact ⟨Nat.le_trans hV (by decide : 16 ≤ 17), by intro h17; omega⟩
  · cases hEleven
  · cases hTwelve
  · cases hThirteen

private theorem active_sixth (K L : Nat) (hK : 6 ≤ K) (hLK : L = K + 1) :
    4 < K ∧ 5 < K ∧ 5 < L := by omega

private theorem nine_reverse_one (x : Nat) (hx : x ≤ 1)
    (h : 1 = (9 + x) / 10) : x = 1 := by omega

theorem physical_ten_ancestor_sixth_window
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hK : 6 ≤ K) (hU4 : u 4 = 10) :
    AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧
    u 5 ≤ 17 ∧ (u 5 = 17 → carry u (L - 6) = 0) := by
  have hSavedHistory := hHistory
  have hSavedAncestor := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hMapQ, _hMapS,
    _hWidth, _hWhole, hQ, _hS⟩ := hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, _hSL5,
    _hQB4, _hFlat4, _hGrow4, hCases, _hEighteen⟩ := hAncestor
  have hCases10 : TenElevenAncestorCases 10 (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) := by
    simpa only [hU4] using hCases
  obtain ⟨h4K, h5K, h5L⟩ := active_sixth K L hK hLK
  have hDelay : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hEmit : u 5 = (q 5 + carry q 5) % 10 +
      (q 4 + carry q (K - 5)) % 10 := by
    simpa only [hDelay] using
      (hMapQ 5 h5L).symm.trans (folded_emission_overflow q K 5 h5K hQ.1)
  have hWindow := ten_ancestor_sixth_digit_window
    (q 4) (s 4) (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) (u 5) (q 5) hCases10
    (carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5))
    (hq.2.2.1 5 h5K) hEmit
  refine ⟨hSavedHistory, hSavedAncestor, hWindow.1, ?_⟩
  intro h17
  obtain ⟨_hQ4, hQL5, hQ5, hQB5⟩ := hWindow.2 h17
  have hQL6 : carry q 6 = 0 := by
    change (q 5 + carry q 5) / 10 = 0
    simp only [hQ5, hQL5, Nat.add_zero, Nat.reduceDiv]
  have hQB6 : carry q (K - 6) = 1 := by
    apply nine_reverse_one _ (carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6))
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ5, hQB5] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  exact growing_zero_low_nine_output_reverse_zero
    q u K L 5 hq hu hLK h5K hQ.1 hMapQ hQ5 hQL6 hQB6

#print axioms ten_ancestor_sixth_digit_window
#print axioms physical_ten_ancestor_sixth_window
end P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry
