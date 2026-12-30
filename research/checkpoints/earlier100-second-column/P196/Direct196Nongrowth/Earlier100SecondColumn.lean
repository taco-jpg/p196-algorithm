import P196.Foundations.LychrelDigitSums

/-!
The complete second-column profile for the earlier100 clock in the original
K3-not-nine first-hit cover. The input has outer coefficient11; it grows once,
then takes two nongrowing steps, ending with outer coefficient10 or11.

All intermediate words are the actual normalized images of the SAME input.
The sixteen scalar rows below are necessary conditions, not realizability
claims. No selected Original24 seed, first-hit exclusion, or196 verdict is
assumed or asserted.
-/
namespace P196.Direct196Nongrowth.Earlier100SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Sixteen complete rows, with correlated second-column reflected carries.
The arguments are U1,V1,R1,G0,G1 and back carries U(L-1),V(L-1),R(L-1),
where V,R,G have width L+1. The two latter indices are one layer inward
from their reflected boundary after processing the second coefficient. -/
def SecondProfiles (a b c g z h k j : Nat) : Prop :=
  j ≤ 1 ∧
  ((((a = 7 ∧ h = 0) ∨ (a = 16 ∧ h = 1)) ∧
      b = 9 ∧ c = 9 ∧ k = 1 ∧
      ((g = 10 ∧ z = 18 ∧ j = 0) ∨ (g = 11 ∧ z = 9 ∧ j = 1))) ∨
   (((a = 8 ∧ h = 0) ∨ (a = 17 ∧ h = 1)) ∧ b = 10 ∧ g = 10 ∧
      ((c = 0 ∧ k = 0 ∧ z = j) ∨ (c = 1 ∧ k = 1 ∧ z = 2 + j))) ∨
   (a = 18 ∧ h = 1 ∧ b = 11 ∧ g = 10 ∧
      ((c = 2 ∧ k = 0 ∧ z = 4 + j) ∨ (c = 3 ∧ k = 1 ∧ z = 6 + j))))

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem solve_sum (x y z : Nat) (he : x + y = z) : x = z - y := by omega

private theorem scalar_profiles
    (a b c g z h k j s : Nat)
    (ha : a ≤ 18) (hs : s ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (hh : h = (a + s) / 10)
    (hb : b + 10 * ((a + 1) / 10 + 1) = a + 12 + h)
    (hkOuter : 1 = (b + k) / 10)
    (hc : c + 10 * (b / 10 + 1) = 2 * b + k)
    (hg : g = 10 + (c + j) / 10)
    (hz : z + 10 * (c / 10 + (c + j) / 10) = 2 * c + j) :
    SecondProfiles a b c g z h k j := by
  have hChoices : (a = 7 ∧ b = 9 ∧ h = 0) ∨
      (a = 8 ∧ b = 10 ∧ h = 0) ∨ (a = 16 ∧ b = 9 ∧ h = 1) ∨
      (a = 17 ∧ b = 10 ∧ h = 1) ∨ (a = 18 ∧ b = 11 ∧ h = 1) := by
    clear hc hg hz hj c g z j
    by_cases ha8 : a ≤ 8
    · have hh0 : h = 0 := by omega
      have haq : (a + 1) / 10 = 0 := by omega
      rw [haq, hh0] at hb
      omega
    · by_cases ha9 : a = 9
      · subst a
        have hh1 : h ≤ 1 := by omega
        simp only [Nat.reduceAdd, Nat.reduceDiv] at hb
        omega
      · have hh1 : h = 1 := by omega
        have haq : (a + 1) / 10 = 1 := by omega
        rw [haq, hh1] at hb
        omega
  have hkCases := bit_cases k hk
  have hjCases := bit_cases j hj
  have hcValue := solve_sum c (10 * (b / 10 + 1)) (2 * b + k) hc
  have hzValue := solve_sum z (10 * (c / 10 + (c + j) / 10)) (2 * c + j) hz
  subst z
  subst g
  subst c
  rcases hChoices with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hkCases with rfl | rfl <;>
    rcases hjCases with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv] at hkOuter <;>
    cases hkOuter <;> unfold SecondProfiles <;> decide

#check scalar_profiles

/-- Complete physical second-column cover for the earlier100 arm.
There is no bound or selection on the tail beyond finite-word admissibility. -/
theorem physical100_second_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 11)
    (hcU : carry u L = 1)
    (hcV : carry (nextColumns u L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns u L) (L + 1)) (L + 1) = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) (L + 1)) (L + 1) 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    let g := nextColumns r (L + 1)
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) := by
  let v := nextColumns u L
  let r := nextColumns v (L + 1)
  let g := nextColumns r (L + 1)
  change carry v (L + 1) = 0 at hcV
  change carry r (L + 1) = 0 at hcR
  have hv : Admissible (L + 1) v := by
    simpa only [nextWidth, hcU, Nat.one_ne_zero, if_false] using admissible_next u L hu
  have hr : Admissible (L + 1) r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v (L + 1) hv
  have huLow : carry u 1 = 1 := by simp only [carry, hu0]
  have hv0eq := next_column_overflow_outer u L hu.1 hcU
  have hv0 : v 0 = 2 := by change v 0 + 10 * carry u 1 = u 0 + 1 at hv0eq; omega
  have hvLow : carry v 1 = 0 := by simp only [carry, hv0]
  have hvBack : carry v L ≤ 1 := carry_bounded v (L + 1) hv.2.2.1 L (by omega)
  have hrBack : carry r L ≤ 1 := carry_bounded r (L + 1) hr.2.2.1 L (by omega)
  have hr0eq := next_column_no_overflow v (L + 1) 0 (by omega) hv.2.2.2.1 hcV
  have hr0eq' : r 0 = 4 + carry v L := by
    change r 0 + 10 * (carry v (0 + 1) + carry v (L + 1 - 0)) =
      2 * v 0 + carry v 0 + carry v (L + 1 - 1 - 0) at hr0eq
    simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, hcV, hvLow,
      show carry v 0 = 0 from rfl, hv0] at hr0eq
    omega
  have hrLow : carry r 1 = 0 := by
    have hSmall : r 0 < 10 := by omega
    simp only [carry, Nat.add_zero, Nat.div_eq_of_lt hSmall]
  have hg0eq := next_column_no_overflow r (L + 1) 0 (by omega) hr.2.2.2.1 hcR
  have hg0eq' : g 0 = 2 * r 0 + carry r L := by
    change g 0 + 10 * (carry r (0 + 1) + carry r (L + 1 - 0)) =
      2 * r 0 + carry r 0 + carry r (L + 1 - 1 - 0) at hg0eq
    simp only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, hcR, hrLow,
      show carry r 0 = 0 from rfl] at hg0eq
    omega
  change g 0 = 10 ∨ g 0 = 11 at hG
  have hr0 : r 0 = 5 := by omega
  have hvBackOne : carry v L = 1 := by omega
  have huHighEq := (folded_carry_transition u L 1 (by omega) hu.2.2.2.1).2
  have hvHighEq := (folded_carry_transition v (L + 1) 1 (by omega) hv.2.2.2.1).2
  have hrHighEq := (folded_carry_transition r (L + 1) 1 (by omega) hr.2.2.2.1).2
  have huHighEq' : carry u (L - 1) = (u 1 + carry u (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega] using huHighEq
  have hvHighEq' : 1 = (v 1 + carry v (L - 1)) / 10 := by
    simpa only [Nat.add_sub_cancel, hvBackOne] using hvHighEq
  have hrHighEq' : carry r L = (r 1 + carry r (L - 1)) / 10 := by
    simpa only [Nat.add_sub_cancel] using hrHighEq
  have hu2 : carry u 2 = (u 1 + 1) / 10 := by rw [carry, huLow]
  have hv2 : carry v 2 = v 1 / 10 := by rw [carry, hvLow, Nat.add_zero]
  have hr2 : carry r 2 = r 1 / 10 := by rw [carry, hrLow, Nat.add_zero]
  have hv1eq := next_column_overflow_interior u L 1 (by decide) (by omega)
    hu.2.2.2.1 hcU
  have hv1eq' : v 1 + 10 * ((u 1 + 1) / 10 + 1) =
      u 1 + 12 + carry u (L - 1) := by
    change v 1 + 10 * (carry u 2 + carry u (L - 1 + 1)) =
      u 1 + u 0 + carry u 1 + carry u (L - 1) at hv1eq
    rw [show L - 1 + 1 = L by omega, hcU, hu2, hu0, huLow] at hv1eq
    omega
  have hr1eq := next_column_no_overflow v (L + 1) 1 (by omega) hv.2.2.2.1 hcV
  have hr1eq' : r 1 + 10 * (v 1 / 10 + 1) = 2 * v 1 + carry v (L - 1) := by
    change r 1 + 10 * (carry v 2 + carry v (L + 1 - 1)) =
      2 * v 1 + carry v 1 + carry v (L + 1 - 1 - 1) at hr1eq
    simpa only [Nat.add_sub_cancel, hv2, hvLow, hvBackOne, Nat.add_zero] using hr1eq
  have hg1eq := next_column_no_overflow r (L + 1) 1 (by omega) hr.2.2.2.1 hcR
  have hg1eq' : g 1 + 10 * (r 1 / 10 + (r 1 + carry r (L - 1)) / 10) =
      2 * r 1 + carry r (L - 1) := by
    change g 1 + 10 * (carry r 2 + carry r (L + 1 - 1)) =
      2 * r 1 + carry r 1 + carry r (L + 1 - 1 - 1) at hg1eq
    simpa only [Nat.add_sub_cancel, hr2, hrLow, hrHighEq', Nat.add_zero] using hg1eq
  have hg0eq'' : g 0 = 10 + (r 1 + carry r (L - 1)) / 10 := by
    simpa only [hr0, hrHighEq'] using hg0eq'
  have hs := carry_bounded u L hu.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hk := carry_bounded v (L + 1) hv.2.2.1 (L - 1) (by omega)
  have hj := carry_bounded r (L + 1) hr.2.2.1 (L - 1) (by omega)
  exact ⟨hv0, hr0, hvBackOne,
    scalar_profiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1))
      (carry u (L - 2)) (hu.2.2.1 1 (by omega)) hs hk hj huHighEq'
      hv1eq' hvHighEq' hr1eq' hg0eq'' hg1eq'⟩

/-- The eleven-headed100 arm has only second coefficient9. In particular,
none of the selected G1=2 or G1=11 Original24 heads can occur in this arm. -/
theorem eleven_profile
    (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 11) :
    (a = 7 ∨ a = 16) ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ k = 1 ∧ j = 1 := by
  unfold SecondProfiles at hP
  omega

/-- Before using any first-hit guard, the ten-headed arm has second
coefficient0 through7 or18. -/
theorem ten_profile
    (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 10) :
    z ≤ 7 ∨ z = 18 := by
  unfold SecondProfiles at hP
  omega

/-- Intersecting the existing head cover removes precisely the raw second
coefficients2 and7. This theorem keeps the needed exclusions explicit. -/
theorem ten_profile_after_head_exclusions
    (a b c g z h k j : Nat)
    (hP : SecondProfiles a b c g z h k j) (hg : g = 10)
    (hn2 : z ≠ 2) (hn7 : z ≠ 7) :
    z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 18 := by
  have ht := ten_profile a b c g z h k j hP hg
  omega

#print axioms physical100_second_profiles
#print axioms eleven_profile
#print axioms ten_profile
#print axioms ten_profile_after_head_exclusions

end P196.Direct196Nongrowth.Earlier100SecondColumn
