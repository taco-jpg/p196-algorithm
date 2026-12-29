import Lean
import P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar
import P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-! SOURCE_ONLY_UNCOMPILED.
Reuse the original A7/B1 growing-source balance on the SAME Q->U edge,
then the existing A1 output bound. The G8 output15 state contradicts
this bound at the next active column. No terminal coordinate is assumed. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenEightFifteenScalar
open P196.Direct196Nongrowth.Earlier000TenFourthEightProfiles
open P196.Direct196Nongrowth.Earlier000TenElevenAncestorFifth
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

macro "ExistingTenEightAncestorBase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical
    `P196.Direct196Nongrowth.Earlier000TenEightSixSevenPhysical.ten_ancestor_seven_base))

private theorem seven_coefficient_carry
    (p z : Nat) (hp : p ≤ 1) (hz : z ≤ 1) :
    SevenColumn.carry (7 + 9 * p) z = p := by
  change (7 + 9 * p + z) / 10 = p
  omega

theorem physical_ten_ancestor_eight_upper
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hU4 : u 4 = 10) (hU5 : u 5 = 8) :
    (AncestorHistory s q u J K L ∧ TenElevenAncestorFifth s q u J K) ∧
      q 5 = 1 + 9 * carry q (K - 5) ∧
      carry q 6 = carry q (K - 5) ∧ u 6 ≤ 11 := by
  have hSaved := hHistory
  have hASaved := hAncestor
  obtain ⟨_hK3, _hJ3, hLK, _hKJ, hQU, _hSQ, _hWidth, _hTwo, hQ, _hS⟩ :=
    hHistory
  obtain ⟨_hS3, _hQ3, _hSL4, _hQL4, _hSB4, _hSL5, _hQB4,
    _hS4Eq, _hU4Eq, hCases, _hLast⟩ := hAncestor
  have hQ4 : q 4 = 7 + 9 * carry q 5 :=
    ExistingTenEightAncestorBase (u 4) (q 4) (s 4)
      (carry q (K - 4)) (carry q (K - 5))
      (carry s (J - 5)) (carry q 5) hCases hU4
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have h5K : 5 < K := Nat.lt_trans (by decide : 5 < 6) h6K
  have h4K : 4 < K := Nat.lt_trans (by decide : 4 < 6) h6K
  have hKL : K ≤ L := by
    rw [hLK]
    exact Nat.le_succ K
  have h5L : 5 < L := Nat.lt_of_lt_of_le h5K hKL
  have h6L : 6 < L := Nat.lt_of_lt_of_le h6K hKL
  have hcQ : carry q K = 1 := hQ.1
  have hBitLow := carry_bounded q K hq.2.2.1 5 (Nat.le_of_lt h5K)
  have hBitBack5 := carry_bounded q K hq.2.2.1 (K - 5) (Nat.sub_le K 5)
  have hBitBack6 := carry_bounded q K hq.2.2.1 (K - 6) (Nat.sub_le K 6)
  have hReverse5 : carry q (K - 5) =
      (q 5 + carry q (K - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition q K 5 h5K hq.2.2.2.1).2
  have hDelay5 : extended q K (K - 5) =
      (q 4 + carry q (K - 5)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 4 h4K hq.2.2.2.1
  have hPreviousCarry5 : SevenColumn.carry
      (7 + 9 * carry q 5) (carry q (K - 5)) = carry q 5 :=
    seven_coefficient_carry _ _ hBitLow hBitBack5
  have hOutput5 : 7 + 1 =
      SevenColumn.lowDigit (q 5) (carry q 5) +
      SevenColumn.lowDigit (7 + 9 * carry q 5) (carry q (K - 5)) := by
    simpa only [SevenColumn.lowDigit, hQU 5 h5L, hU5,
      hDelay5, hQ4, Nat.reduceAdd] using
      folded_emission_overflow q K 5 h5K hcQ
  have hReverseBalance5 : SevenColumn.carry (q 5) (carry q (K - 6)) =
      carry q (K - 5) := hReverse5.symm
  have hBalance :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_source_balance
      7 1 (carry q 5) (q 5) (carry q (K - 5)) (carry q (K - 6))
      (by decide) (by decide) (Nat.lt_succ_of_le hBitLow)
      (Nat.lt_succ_of_le (hq.2.2.1 5 h5K))
      (Nat.lt_succ_of_le hBitBack5) (Nat.lt_succ_of_le hBitBack6)
      hPreviousCarry5 hOutput5 hReverseBalance5
  have hQ5 : q 5 = 1 + 9 * carry q (K - 5) := hBalance.1
  have hLow6 : carry q 6 = carry q (K - 5) := by
    change (q 5 + carry q 5) / 10 = carry q (K - 5)
    exact hBalance.2
  have hDelay6 : extended q K (K - 6) =
      (q 5 + carry q (K - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      folded_delay_update q K 5 h5K hq.2.2.2.1
  have hPreviousCarry6 : SevenColumn.carry
      (1 + 9 * carry q (K - 5)) (carry q (K - 6)) =
      carry q (K - 5) := by
    change (1 + 9 * carry q (K - 5) + carry q (K - 6)) / 10 =
      carry q (K - 5)
    rw [← hQ5]
    exact hReverse5.symm
  have hOutput6 : u 6 =
      SevenColumn.lowDigit (q 6) (carry q (K - 5)) +
      SevenColumn.lowDigit (1 + 9 * carry q (K - 5)) (carry q (K - 6)) := by
    simpa only [SevenColumn.lowDigit, hQU 6 h6L, hLow6, hDelay6, hQ5] using
      folded_emission_overflow q K 6 h6K hcQ
  have hBound :=
    Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
      1 (carry q (K - 5)) (u 6) (q 6) (carry q (K - 6))
      (Nat.lt_succ_of_le hBitBack5) (Nat.lt_succ_of_le hBitBack6)
      hPreviousCarry6 hOutput6
  exact ⟨⟨hSaved, hASaved⟩, hQ5, hLow6, hBound.2⟩

theorem physical_ten_eight_fifteen_impossible
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u) (hK : 7 ≤ K)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : TenElevenAncestorFifth s q u J K)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hEight : TenEightUpstream u L)
    (hG15 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 15) : False := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hVFlat : carry v L = 0 := hcV
  have hRFlat : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hVFlat, if_true] using admissible_next v L hv
  have hLK : L = K + 1 := hHistory.2.2.1
  have h6K : 6 < K := Nat.lt_of_lt_of_le (by decide : 6 < 7) hK
  have hKL : K ≤ L := by
    rw [hLK]
    exact Nat.le_succ K
  have h6L : 6 < L := Nat.lt_of_lt_of_le h6K hKL
  have h5L : 5 < L := Nat.lt_trans (by decide : 5 < 6) h6L
  obtain ⟨_hOld, hU4, _hV4, _hR4, hUB5, hVB5, hRB5,
    hUL5, hVL5, hRL5⟩ := hEight
  have hVBack5 : carry v (L - 5) = 1 := hVB5
  have hRBack5 : carry r (L - 5) = 1 := hRB5
  have hVLow5 : carry v 5 = 0 := hVL5
  have hRLow5 : carry r 5 = 0 := hRL5
  have hA5 : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB5] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).2
  have hB5 : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).2
  have hC5 : 1 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 h5L hr.2.2.2.1).2
  have hAB5 : v 5 = (u 5 + 1) % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL5] using
      folded_emission_no_overflow u L 5 h5L hu.2.2.2.1 hcU
  have hBC5 : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 h5L hv.2.2.2.1 hVFlat
  have hCG5 : nextColumns r L 5 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow5, Nat.add_zero] using
      folded_emission_no_overflow r L 5 h5L hr.2.2.2.1 hRFlat
  have hOutput15 : 15 = r 5 % 10 + (r 5 + carry r (L - 6)) % 10 :=
    hG15.symm.trans hCG5
  have hPorts := zero_one_one_fifteen_ports (u 5) (v 5) (r 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded r L hr.2.2.1 (L - 6) (Nat.sub_le L 6))
    hA5 hB5 hC5 hAB5 hBC5 hOutput15
  obtain ⟨hU5, hV5, _hR5, hUB6, hVB6, hRB6⟩ := hPorts
  have hUpper := (physical_ten_ancestor_eight_upper s q u J K L
    hq hK hHistory hAncestor hU4 hU5).2.2.2
  have hUL6 : carry u 6 = 0 := by
    simpa only [Nat.reduceAdd, hU5, hUL5, Nat.reduceDiv] using
      (folded_carry_transition u L 5 h5L hu.2.2.2.1).1
  have hVL6 : carry v 6 = 1 := by
    simpa only [Nat.reduceAdd, hV5, hVLow5, Nat.add_zero, Nat.reduceDiv] using
      (folded_carry_transition v L 5 h5L hv.2.2.2.1).1
  have hA6 : 1 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hB6 : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hC6 : 1 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hAB6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hBC6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hVFlat
  exact three_reverse_one_small_input_impossible (u 6) (v 6) (r 6)
    (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7)) hUpper
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
    hA6 hB6 hC6 hAB6 hBC6

#print axioms physical_ten_ancestor_eight_upper
#print axioms physical_ten_eight_fifteen_impossible
end P196.Direct196Nongrowth.Earlier000TenEightFifteenPhysical
