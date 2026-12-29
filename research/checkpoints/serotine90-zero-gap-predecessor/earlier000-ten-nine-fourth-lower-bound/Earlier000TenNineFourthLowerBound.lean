import P196.Direct196Nongrowth.Earlier000TenNineThirdColumn
import P196.Direct196Nongrowth.Earlier000TenNineThirdScalar

/-!
SOURCE_ONLY_UNCOMPILED at first freeze.
Fourth-column lower bound for the SAME raw000 physical chain.
The complete old full10 physical result remains the first conjunct.
Under width>=4, U2=4 and U3>=9, only G2=9 or G2=17 remains.
No actual-orbit or later terminal100 premise is imported.
-/
namespace P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000TenNineThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem three_le (L : Nat) (hL : 4 ≤ L) : 3 ≤ L := by omega
private theorem two_le (L : Nat) (hL : 4 ≤ L) : 2 ≤ L := by omega
private theorem three_lt (L : Nat) (hL : 4 ≤ L) : 3 < L := by omega
private theorem fourth_sub (L : Nat) : L - 1 - 3 = L - 4 := by omega

private theorem input_fourth_nine (a b : Nat) (ha : 9 ≤ a)
    (h : 0 = (a + b) / 10) : a = 9 ∧ b = 0 := by
  constructor <;> omega

private theorem eighteen_quotient (b : Nat) (hb : b ≤ 1) :
    (18 + b) / 10 = 1 := by omega

private theorem middle_emission (a b : Nat) (h : a + 20 = 36 + b) :
    a = 16 + b := by omega

private theorem high_quotient (a b c : Nat)
    (ha : a = 16 + b) (hb : b ≤ 1) (hc : c ≤ 1) :
    (a + c) / 10 = 1 := by omega

theorem physical000_ten_nine_third_nine_or_seventeen
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 4 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9)
    (hu2 : u 2 = 4) (hu3 : 9 ≤ u 3) :
    ((let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     v 0 = 2 ∧ r 0 = 5 ∧
     carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
     carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
     carry r (L - 1) = g 0 - 10 ∧
     nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
     carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
     0 = (u 1 + carry u (L - 2)) / 10 ∧
     1 = (v 1 + carry v (L - 2)) / 10 ∧
     g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
     SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
     SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17)))) ∧
    (nextColumns (nextColumns (nextColumns u L) L) L 2 = 9 ∨
     nextColumns (nextColumns (nextColumns u L) L) L 2 = 17) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  change g 0 = 10 at hG
  change g 1 = 9 at hG1
  have hOld := physical000_ten_nine_third_profiles
    u L hu (three_le L hL) hu0 hcU hcV hcR hG hG1
  have hP : ThirdProfiles (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) :=
    hOld.2.1
  have hProfiles := four_output_profile
    (u 2) (v 2) (r 2) (g 2)
    (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) hP hu2
  refine ⟨hOld, ?_⟩
  change g 2 = 9 ∨ g 2 = 17
  rcases hProfiles with hEight | hNine
  · right
    obtain ⟨hV2, hBackU3, _, hOutput⟩ := hEight
    have hPorts := physical000_ten_nine_profile
      u L hu (two_le L hL) hu0 hcU hcV hcR hG hG1
    obtain ⟨_, _, _, _, _, _, hLowU2, hLowV2, _⟩ := hPorts
    have h3 : 3 < L := three_lt L hL
    have hv : Admissible L v := by
      simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
    have hr : Admissible L r := by
      simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
    have hFoldU := (folded_carry_transition u L 3 h3 hu.2.2.2.1).2
    have hU3Equation : 0 = (u 3 + carry u (L - 4)) / 10 := by
      simpa only [fourth_sub L, hBackU3] using hFoldU
    obtain ⟨hU3, hBackU4⟩ := input_fourth_nine
      (u 3) (carry u (L - 4)) hu3 hU3Equation
    have hLowU3 : carry u 3 = 0 := by
      calc
        carry u 3 = (u 2 + carry u 2) / 10 := rfl
        _ = 0 := by rw [hu2, hLowU2]
    have hLowU4 : carry u 4 = 0 := by
      calc
        carry u 4 = (u 3 + carry u 3) / 10 := rfl
        _ = 0 := by rw [hU3, hLowU3]
    have hEmissionU := next_column_no_overflow u L 3 h3 hu.2.2.2.1 hcU
    have hV3 : v 3 = 18 := by
      change v 3 + 10 * (carry u 4 + carry u (L - 3)) =
        2 * u 3 + carry u 3 + carry u (L - 1 - 3) at hEmissionU
      simpa only [fourth_sub L, hLowU4, hBackU3, hU3, hLowU3,
        hBackU4, Nat.add_zero, Nat.mul_zero, Nat.reduceMul] using hEmissionU
    have hBackV4Bound :=
      carry_bounded v L hv.2.2.1 (L - 4) (Nat.sub_le L 4)
    have hFoldV := (folded_carry_transition v L 3 h3 hv.2.2.2.1).2
    have hBackV3 : carry v (L - 3) = 1 := by
      calc
        carry v (L - 3) = (18 + carry v (L - 4)) / 10 := by
          simpa only [fourth_sub L, hV3] using hFoldV
        _ = 1 := eighteen_quotient (carry v (L - 4)) hBackV4Bound
    have hLowV3 : carry v 3 = 0 := by
      calc
        carry v 3 = (v 2 + carry v 2) / 10 := rfl
        _ = 0 := by rw [hV2, hLowV2]
    have hLowV4 : carry v 4 = 1 := by
      calc
        carry v 4 = (v 3 + carry v 3) / 10 := rfl
        _ = 1 := by rw [hV3, hLowV3]
    have hEmissionV := next_column_no_overflow v L 3 h3 hv.2.2.2.1 hcV
    have hR3Balance : r 3 + 20 = 36 + carry v (L - 4) := by
      change r 3 + 10 * (carry v 4 + carry v (L - 3)) =
        2 * v 3 + carry v 3 + carry v (L - 1 - 3) at hEmissionV
      simpa only [fourth_sub L, hLowV4, hBackV3, hV3, hLowV3,
        Nat.add_zero, Nat.reduceAdd, Nat.reduceMul] using hEmissionV
    have hR3 : r 3 = 16 + carry v (L - 4) :=
      middle_emission (r 3) (carry v (L - 4)) hR3Balance
    have hBackR4Bound :=
      carry_bounded r L hr.2.2.1 (L - 4) (Nat.sub_le L 4)
    have hFoldR := (folded_carry_transition r L 3 h3 hr.2.2.2.1).2
    have hBackR3 : carry r (L - 3) = 1 := by
      calc
        carry r (L - 3) = (r 3 + carry r (L - 4)) / 10 := by
          simpa only [fourth_sub L] using hFoldR
        _ = 1 := high_quotient
          (r 3) (carry v (L - 4)) (carry r (L - 4))
          hR3 hBackV4Bound hBackR4Bound
    simpa only [hBackV3, hBackR3, Nat.reduceMul, Nat.reduceAdd] using hOutput
  · left
    exact hNine.2.2.2.2.2

#print axioms physical000_ten_nine_third_nine_or_seventeen

end P196.Direct196Nongrowth.Earlier000TenNineFourthLowerBound
