import P196.Direct196Nongrowth.Earlier000TenElevenFifth
import P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

/-! SOURCE_ONLY_UNCOMPILED.
The original G3=10,G4=5 balances give U5<=1, whereas the SAME Q->U
growing map and retained U4=10 ancestor cases give U5>=6.
The latter bound reuses the existing public growing_output_bounds at A=7.
No terminal low-column or global palindrome input is required. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TenElevenFifth
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem five_ports_core
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 5 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 2 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem ten_five_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 5 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 1 ∧ c = 2 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  exact five_ports_core a b c x y z hc hx hy hz hAB hBC hCG

private theorem triple_zero_core
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10) : a ≤ 1 := by
  have hA9 : a ≤ 9 := by omega
  have hC9 : c ≤ 9 := by omega
  have hBMod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  have hBYMod : (b + y) % 10 = b + y := Nat.mod_eq_of_lt (by omega)
  rw [hBMod, hBYMod] at hBC
  have hB4 : b ≤ 4 := by omega
  by_cases hA8 : a ≤ 8
  · have hALow : (a + 1) % 10 = a + 1 := Nat.mod_eq_of_lt (by omega)
    have hAHigh : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
    rw [hALow, hAHigh] at hAB
    omega
  · have hNine : a = 9 := by omega
    have hXZero : x = 0 := by omega
    rw [hNine, hXZero] at hAB
    simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hAB
    omega

theorem three_reverse_zero_sixth_upper
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10) : a ≤ 1 := by
  exact triple_zero_core a b c x y z hA hB hC hAB hBC

private theorem active_sixth (L : Nat) (hL : 6 ≤ L) : 5 < L := by omega

theorem physical_ten_five_sixth_upper
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : TenElevenFifthResult u L 10 5) :
    TenElevenFifthResult u L 10 5 ∧ u 4 = 10 ∧ u 5 ≤ 1 := by
  have hSaved := hP
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hU3, _hV3, _hR3, _hUB4, _hVB4, _hRB4,
    _hUL4, _hVL4, hRL4, hUL5, hVL5, _hRange, _hVBound, _hRBound,
    _hA4, _hB4, _hC4, hAB4, hBC4, hCG4, hTen, _hEleven⟩ := hP
  have hRL5 : carry r 5 = (r 4 + 1) / 10 := by
    change (r 4 + carry r 4) / 10 = (r 4 + 1) / 10
    rw [hRL4]
  have hCGFive : 5 + 10 * ((r 4 + 1) / 10) =
      2 * r 4 + 1 + carry r (L - 5) := by
    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4
  obtain ⟨hU4, _hV4, _hR4, hUB5, hVB5, hRB5⟩ :=
    ten_five_fifth_ports (u 4) (v 4) (r 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      (hTen rfl).2
      (carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5))
      (carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5))
      hAB4 hBC4 hCGFive
  have hi : 5 < L := active_sixth L hL
  have hA : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 hi hu.2.2.2.1).2
  have hB : 0 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB5] using
      (folded_carry_transition v L 5 hi hv.2.2.2.1).2
  have hC : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB5] using
      (folded_carry_transition r L 5 hi hr.2.2.2.1).2
  have hAB : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
  have hBC : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0
  exact ⟨hSaved, hU4, three_reverse_zero_sixth_upper (u 5) (v 5) (r 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    hA hB hC hAB hBC⟩

private theorem ten_ancestor_ports (q s x y z low : Nat)
    (h : TenElevenAncestorCases 10 q s x y z low) :
    q = 7 + 9 * low ∧ x = low := by
  rcases h with ⟨hNine, _⟩ | ⟨_, hTen⟩ | ⟨hEleven, _⟩ |
    ⟨hTwelve, _⟩ | ⟨hThirteen, _⟩
  · cases hNine
  · rcases hTen with ⟨hQ, _hS, hX, _hZ, hLow⟩ |
      ⟨hQ, _hS, hX, _hZ, hLow⟩
    · simp only [hQ, hX, hLow, Nat.mul_zero, Nat.add_zero, and_self]
    · simp only [hQ, hX, hLow, Nat.mul_one, Nat.reduceAdd, and_self]
  · cases hEleven
  · cases hTwelve
  · cases hThirteen

private theorem active_growing_sixth (K L : Nat) (hK : 6 ≤ K)
    (hLK : L = K + 1) : 4 < K ∧ 5 < K ∧ 5 < L := by omega

theorem physical_ten_ancestor_sixth_lower
    (s q u : Nat → Nat) (J K L : Nat) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hK : 6 ≤ K) (hU4 : u 4 = 10) :
    AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K ∧ 6 ≤ u 5 := by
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
  obtain ⟨hQ4, hBack⟩ := ten_ancestor_ports (q 4) (s 4)
    (carry q (K - 4)) (carry q (K - 5))
    (carry s (J - 5)) (carry q 5) hCases10
  obtain ⟨h4K, h5K, h5L⟩ := active_growing_sixth K L hK hLK
  have hReverse : SevenColumn.carry (7 + 9 * carry q 5)
      (carry q (K - 5)) = carry q 5 := by
    have h := (folded_carry_transition q K 4 h4K hq.2.2.2.1).2
    change (7 + 9 * carry q 5 + carry q (K - 5)) / 10 = carry q 5
    simpa only [Nat.sub_sub, Nat.reduceAdd, hQ4, hBack] using h.symm
  have hDelay : extended q K (K - 5) = (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hEmit : u 5 = SevenColumn.lowDigit (q 5) (carry q 5) +
      SevenColumn.lowDigit (7 + 9 * carry q 5) (carry q (K - 5)) := by
    change u 5 = (q 5 + carry q 5) % 10 +
      (7 + 9 * carry q 5 + carry q (K - 5)) % 10
    simpa only [hDelay, hQ4] using
      (hMapQ 5 h5L).symm.trans (folded_emission_overflow q K 5 h5K hQ.1)
  have hLowBound := carry_bounded q K hq.2.2.1 5 (Nat.le_of_lt h5K)
  have hBackBound := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hLower := (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    7 (carry q 5) (u 5) (q 5) (carry q (K - 5))
    (Nat.lt_succ_of_le hLowBound) (Nat.lt_succ_of_le hBackBound) hReverse hEmit).1
  exact ⟨hSavedHistory, hSavedAncestor, Nat.le_of_succ_le_succ hLower⟩

#print axioms ten_five_fifth_ports
#print axioms three_reverse_zero_sixth_upper
#print axioms physical_ten_five_sixth_upper
#print axioms physical_ten_ancestor_sixth_lower
end P196.Direct196Nongrowth.Earlier000TenFourthFiveObstruction
