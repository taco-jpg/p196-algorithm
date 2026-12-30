import P196.Direct196Nongrowth.Earlier000SecondColumn
import P196.Direct196Nongrowth.Earlier000TenNineThirdScalar

/-!
Physical attachment of the exact third-column scalar equations to the SAME
raw000 images. The whole complete second-column result remains the first
conjunct. The two small-prefix exclusions are returned conditional inlets,
not caller assumptions. No positive-age or canonical-orbit premise is added.
-/
namespace P196.Direct196Nongrowth.Earlier000TenNineThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem two_le (L : Nat) (hL : 3 ≤ L) : 2 ≤ L := by omega
private theorem two_lt (L : Nat) (hL : 3 ≤ L) : 2 < L := by omega
private theorem third_sub (L : Nat) : L - 1 - 2 = L - 3 := by omega

theorem physical000_ten_nine_third_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9) :
    (let v := nextColumns u L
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
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  change g 0 = 10 at hG
  change g 1 = 9 at hG1
  have hSecond := physical000_second_profiles u L hu (two_le L hL)
    hu0 hcU hcV hcR (Or.inl hG)
  have hPorts := physical000_ten_nine_profile u L hu (two_le L hL)
    hu0 hcU hcV hcR hG hG1
  obtain ⟨_, _, _, hBackU2, hBackV2, hBackR2, hLowU2, hLowV2, hLowR2⟩ := hPorts
  have h2 : 2 < L := two_lt L hL
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have hFoldU := (folded_carry_transition u L 2 h2 hu.2.2.2.1).2
  have hFoldV := (folded_carry_transition v L 2 h2 hv.2.2.2.1).2
  have hFoldR := (folded_carry_transition r L 2 h2 hr.2.2.2.1).2
  have hU : 0 = (u 2 + carry u (L - 3)) / 10 := by
    simpa only [third_sub L, hBackU2] using hFoldU
  have hV : 0 = (v 2 + carry v (L - 3)) / 10 := by
    simpa only [third_sub L, hBackV2] using hFoldV
  have hR : 1 = (r 2 + carry r (L - 3)) / 10 := by
    simpa only [third_sub L, hBackR2] using hFoldR
  have hLowU3 : carry u 3 = u 2 / 10 := by
    rw [carry, hLowU2, Nat.add_zero]
  have hLowV3 : carry v 3 = (v 2 + 1) / 10 := by
    rw [carry, hLowV2]
  have hLowR3 : carry r 3 = r 2 / 10 := by
    rw [carry, hLowR2, Nat.add_zero]
  have hEmissionU := next_column_no_overflow u L 2 h2 hu.2.2.2.1 hcU
  have hUV : v 2 + 10 * (u 2 / 10) =
      2 * u 2 + carry u (L - 3) := by
    change v 2 + 10 * (carry u 3 + carry u (L - 2)) =
      2 * u 2 + carry u 2 + carry u (L - 1 - 2) at hEmissionU
    simpa only [third_sub L, hLowU3, hBackU2, hLowU2, Nat.add_zero] using hEmissionU
  have hEmissionV := next_column_no_overflow v L 2 h2 hv.2.2.2.1 hcV
  have hVR : r 2 + 10 * ((v 2 + 1) / 10) =
      2 * v 2 + 1 + carry v (L - 3) := by
    change r 2 + 10 * (carry v 3 + carry v (L - 2)) =
      2 * v 2 + carry v 2 + carry v (L - 1 - 2) at hEmissionV
    simpa only [third_sub L, hLowV3, hBackV2, hLowV2, Nat.add_zero] using hEmissionV
  have hEmissionR := next_column_no_overflow r L 2 h2 hr.2.2.2.1 hcR
  have hRG : g 2 + 10 * (r 2 / 10 + 1) =
      2 * r 2 + carry r (L - 3) := by
    change g 2 + 10 * (carry r 3 + carry r (L - 2)) =
      2 * r 2 + carry r 2 + carry r (L - 1 - 2) at hEmissionR
    simpa only [third_sub L, hLowR3, hBackR2, hLowR2, Nat.add_zero] using hEmissionR
  have hx := carry_bounded u L hu.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hy := carry_bounded v L hv.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hz := carry_bounded r L hr.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hP : ThirdProfiles (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) :=
    ⟨hu.2.2.1 2 h2, hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩
  exact ⟨hSecond, hP,
    third_profile_bounds (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) hP,
    fun hn2 hn3 =>
      after_two_small_prefix_exclusions (u 2) (v 2) (r 2) (g 2)
        (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) hP hn2 hn3⟩

#print axioms physical000_ten_nine_third_profiles

end P196.Direct196Nongrowth.Earlier000TenNineThirdColumn
