import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhScalar

/-! SOURCE_ONLY_UNCOMPILED. SAME U/V/R physical edge and exact reflected ports. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem physical_six_ten_seventh_nines
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU6 : u 6 = 5)
    (hV6 : nextColumns u L 6 = 12)
    (hR6 : nextColumns (nextColumns u L) L 6 = 5)
    (hUB7 : carry u (L - 7) = 1)
    (hVB7 : carry (nextColumns u L) (L - 7) = 1)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0)
    (hUpper : u 7 ≤ 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 0 ∧
    carry u (L - 8) = 1 ∧ carry v (L - 8) = 1 ∧
    (g 7 = 0 ∨ g 7 = 1) ∧ carry r (L - 8) = g 7 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  have h7L : 7 < L := by omega
  have h6Le : 6 ≤ L := by omega
  have hV6' : v 6 = 12 := hV6
  have hR6' : r 6 = 5 := hR6
  have hVB7' : carry v (L - 7) = 1 := hVB7
  have hRB7' : carry r (L - 7) = 0 := hRB7
  have hUL7 : carry u 7 = 0 := by
    have hb := carry_bounded u L hu.2.2.1 6 h6Le
    change (u 6 + carry u 6) / 10 = 0
    omega
  have hVL7 : carry v 7 = 1 := by
    have hb := carry_bounded v L hv.2.2.1 6 h6Le
    change (v 6 + carry v 6) / 10 = 1
    omega
  have hRL7 : carry r 7 = 0 := by
    have hb := carry_bounded r L hr.2.2.1 6 h6Le
    change (r 6 + carry r 6) / 10 = 0
    omega
  have hUL8 : carry u 8 = u 7 / 10 := by
    change (u 7 + carry u 7) / 10 = u 7 / 10
    rw [hUL7, Nat.add_zero]
  have hVL8 : carry v 8 = (v 7 + 1) / 10 := by
    change (v 7 + carry v 7) / 10 = (v 7 + 1) / 10
    rw [hVL7]
  have hRL8 : carry r 8 = r 7 / 10 := by
    change (r 7 + carry r 7) / 10 = r 7 / 10
    rw [hRL7, Nat.add_zero]
  have hA : 1 = (u 7 + carry u (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUB7] using
      (folded_carry_transition u L 7 h7L hu.2.2.2.1).2
  have hB : 1 = (v 7 + carry v (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVB7'] using
      (folded_carry_transition v L 7 h7L hv.2.2.2.1).2
  have hC : 0 = (r 7 + carry r (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRB7'] using
      (folded_carry_transition r L 7 h7L hr.2.2.2.1).2
  have hAB : v 7 + 10 * (u 7 / 10 + 1) =
      2 * u 7 + carry u (L - 8) := by
    have h := next_column_no_overflow u L 7 h7L hu.2.2.2.1 hcU
    change v 7 + 10 * (carry u 8 + carry u (L - 7)) =
      2 * u 7 + carry u 7 + carry u (L - 1 - 7) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hUL8, hUB7, hUL7, Nat.add_zero] using h
  have hBC : r 7 + 10 * ((v 7 + 1) / 10 + 1) =
      2 * v 7 + 1 + carry v (L - 8) := by
    have h := next_column_no_overflow v L 7 h7L hv.2.2.2.1 hcV0
    change r 7 + 10 * (carry v 8 + carry v (L - 7)) =
      2 * v 7 + carry v 7 + carry v (L - 1 - 7) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL8, hVB7', hVL7] using h
  have hCG : g 7 + 10 * (r 7 / 10) =
      2 * r 7 + carry r (L - 8) := by
    have h := next_column_no_overflow r L 7 h7L hr.2.2.2.1 hcR0
    change g 7 + 10 * (carry r 8 + carry r (L - 7)) =
      2 * r 7 + carry r 7 + carry r (L - 1 - 7) at h
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRL8, hRB7', hRL7, Nat.add_zero] using h
  exact six_ten_seventh_forced_nines (u 7) (v 7) (r 7) (g 7)
    (carry u (L - 8)) (carry v (L - 8)) (carry r (L - 8))
    hUpper
    (carry_bounded u L hu.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded v L hv.2.2.1 (L - 8) (Nat.sub_le L 8))
    (carry_bounded r L hr.2.2.1 (L - 8) (Nat.sub_le L 8))
    hA hB hC hAB hBC hCG

#print axioms physical_six_ten_seventh_nines
end P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical
