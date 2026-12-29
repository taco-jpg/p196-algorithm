import P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. SAME three original flat rows at G5=6. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_six_matched_next_rows
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU5 : u 5 = 10) (hV5 : nextColumns u L 5 = 1)
    (hR5 : nextColumns (nextColumns u L) L 5 = 3)
    (hUB6 : carry u (L - 6) = 0)
    (hVB6 : carry (nextColumns u L) (L - 6) = 1)
    (hRB6 : carry (nextColumns (nextColumns u L) L) (L - 6) = 0)
    (hG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = 0 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 6 = 1 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 6 = 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((g 6 = 0 ∨ g 6 = 1) ∧ u 6 = 4 ∧ v 6 = 10 ∧ r 6 = 0 ∧
      carry u (L - 7) = 1 ∧ carry v (L - 7) = 0 ∧ carry r (L - 7) = g 6) ∨
    (g 6 = 10 ∧ u 6 = 5 ∧ v 6 = 12 ∧ r 6 = 5 ∧
      carry u (L - 7) = 1 ∧ carry v (L - 7) = 1 ∧ carry r (L - 7) = 0) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  have h5L : 5 ≤ L := by omega
  have h6L : 6 < L := by omega
  have hUL5Bound := carry_bounded u L hu.2.2.1 5 h5L
  have hVL5Bound := carry_bounded v L hv.2.2.1 5 h5L
  have hRL5Bound := carry_bounded r L hr.2.2.1 5 h5L
  have hV5' : v 5 = 1 := hV5
  have hR5' : r 5 = 3 := hR5
  have hVB6' : carry v (L - 6) = 1 := hVB6
  have hRB6' : carry r (L - 6) = 0 := hRB6
  have hUL6 : carry u 6 = 1 := by
    change (u 5 + carry u 5) / 10 = 1
    rw [hU5]
    omega
  have hVL6 : carry v 6 = 0 := by
    change (v 5 + carry v 5) / 10 = 0
    rw [hV5']
    omega
  have hRL6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    rw [hR5']
    omega
  have hUBack : 0 = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB6] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hVBack : 1 = (v 6 + carry v (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB6'] using
      (folded_carry_transition v L 6 h6L hv.2.2.2.1).2
  have hRBack : 0 = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB6'] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hUV : v 6 = (u 6 + 1) % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL6] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hVR : r 6 = v 6 % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL6, Nat.add_zero] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hcV0
  have hRG : g 6 = r 6 % 10 + (r 6 + carry r (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL6, Nat.add_zero] using
      folded_emission_no_overflow r L 6 h6L hr.2.2.2.1 hcR0
  exact six_matched_next_rows (u 6) (v 6) (r 6) (g 6)
    (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
    (carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7))
    (carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7))
    hG6 hUBack hVBack hRBack hUV hVR hRG

#print axioms physical_six_matched_next_rows
end P196.Direct196Nongrowth.Earlier000TenOneSixSeventhPhysical
