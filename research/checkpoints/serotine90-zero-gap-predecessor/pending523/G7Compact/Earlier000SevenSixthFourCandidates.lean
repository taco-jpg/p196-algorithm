import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The original flat U/V/R sixth-column carry state leaves four U candidates.
The full actual consumer separately reuses the prior exclusions of4 and7. -/
namespace P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

theorem flat_sixth_four_candidates
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hUBack : 0 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10) :
    a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
  have hAM : a % 10 = a := Nat.mod_eq_of_lt (by omega)
  have hAXM : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
  rw [hAM, hAXM] at hUV
  have hBLower : 9 ≤ b := by omega
  have hBUpper : b ≤ 18 := by omega
  have hALower : 4 ≤ a := by omega
  have hAUpper : a ≤ 7 := by
    by_cases hB9 : b = 9
    · omega
    · have hBQ : b / 10 = 1 := by omega
      have hBM := Nat.mod_add_div b 10
      have hBYM := Nat.mod_add_div (b + y) 10
      rw [hBQ] at hBM
      rw [← hVBack] at hBYM
      omega
  omega

theorem physical_flat_sixth_four_candidates
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hULow5 : carry u 5 = 0)
    (hVLow5 : carry (nextColumns u L) 5 = 0)
    (hUBack5 : carry u (L - 5) = 0)
    (hVBack5 : carry (nextColumns u L) (L - 5) = 1)
    (hRBack5 : carry (nextColumns (nextColumns u L) L) (L - 5) = 0) :
    u 5 = 4 ∨ u 5 = 5 ∨ u 5 = 6 ∨ u 5 = 7 := by
  let v := nextColumns u L
  let r := nextColumns v L
  change carry v L = 0 at hcV
  change carry v 5 = 0 at hVLow5
  change carry v (L - 5) = 1 at hVBack5
  change carry r (L - 5) = 0 at hRBack5
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have h5 : 5 < L := by omega
  have hUReverse : 0 = (u 5 + carry u (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUBack5] using
      (folded_carry_transition u L 5 h5 hu.2.2.2.1).2
  have hVReverse : 1 = (v 5 + carry v (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVBack5] using
      (folded_carry_transition v L 5 h5 hv.2.2.2.1).2
  have hRReverse : 0 = (r 5 + carry r (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRBack5] using
      (folded_carry_transition r L 5 h5 hr.2.2.2.1).2
  have hUV : v 5 = u 5 % 10 + (u 5 + carry u (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow5, Nat.add_zero] using
      folded_emission_no_overflow u L 5 h5 hu.2.2.2.1 hcU
  have hVR : r 5 = v 5 % 10 + (v 5 + carry v (L - 6)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow5, Nat.add_zero] using
      folded_emission_no_overflow v L 5 h5 hv.2.2.2.1 hcV
  exact flat_sixth_four_candidates (u 5) (v 5) (r 5)
    (carry u (L - 6)) (carry v (L - 6)) (carry r (L - 6))
    (carry_bounded u L hu.2.2.1 (L - 6) (Nat.sub_le L 6))
    (carry_bounded v L hv.2.2.1 (L - 6) (Nat.sub_le L 6))
    hUReverse hVReverse hRReverse hUV hVR

#print axioms flat_sixth_four_candidates
#print axioms physical_flat_sixth_four_candidates
end P196.Direct196Nongrowth.Earlier000SevenSixthFourCandidates
