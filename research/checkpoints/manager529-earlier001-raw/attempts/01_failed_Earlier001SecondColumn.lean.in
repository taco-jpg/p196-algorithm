import P196.Foundations.LychrelDigitSums

/-!
Complete second-column restrictions for the original earlier001 clock.
The SAME physical input U takes two nongrowing steps and one growing step:
outer coefficients 2 -> 4 -> 9 -> 10. The eighteen scalar profiles are
necessary conditions for arbitrary admissible tails, not realizability
claims and not a global first-hit exclusion.
-/
namespace P196.Direct196Nongrowth.Earlier001SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Arguments are U1,V1,R1,G1 and reflected carries
U(L-2),V(L-2),R(L-2). The last four disjuncts each retain both k and j bits. -/
def SecondProfiles (a b c z h k j : Nat) : Prop :=
  k ≤ 1 ∧ j ≤ 1 ∧
  ((a = 4 ∧ b = 9 ∧ c = 9 ∧ z = 9 ∧ h = 1 ∧ k = 1 ∧ j = 1) ∨
   (a = 7 ∧ b = 14 ∧ c = 9 ∧ z = 9 ∧ h = 0 ∧ k = 1 ∧ j = 1) ∨
   (a = 7 ∧ b = 15 ∧ c = 10 + k ∧ z = k ∧ h = 1) ∨
   (a = 8 ∧ b = 16 ∧ c = 12 + k ∧ z = 2 + k ∧ h = 0) ∨
   (a = 8 ∧ b = 17 ∧ c = 14 + k ∧ z = 4 + k ∧ h = 1) ∨
   (a = 9 ∧ b = 18 ∧ c = 16 + k ∧ z = 6 + k ∧ h = 0))

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem solve_sum (x y z : Nat) (he : x + y = z) : x = z - y := by omega

private theorem middle_second_bound (b c k j : Nat)
    (hb : b ≤ 18) (hk : k ≤ 1) (hj : j ≤ 1)
    (hkOuter : 1 = (b + k) / 10)
    (hc : c + 10 * (b / 10 + 1) = 2 * b + k)
    (hjOuter : 1 = (c + j) / 10) :
    b = 9 ∨ b = 14 ∨ 15 ≤ b := by omega

private theorem scalar_profiles (a b c z h k j : Nat)
    (hh : h ≤ 1) (hk : k ≤ 1) (hj : j ≤ 1)
    (ha : a + h ≤ 9) (hb : b = 2 * a + h)
    (hkOuter : 1 = (b + k) / 10)
    (hc : c + 10 * (b / 10 + 1) = 2 * b + k)
    (hjOuter : 1 = (c + j) / 10)
    (hz : z + 10 * (c / 10 + 1) = c + 10) :
    SecondProfiles a b c z h k j := by
  have hb18 : b ≤ 18 := by omega
  have hm := middle_second_bound b c k j hb18 hk hj hkOuter hc hjOuter
  have hChoices :
      (a = 4 ∧ b = 9 ∧ h = 1) ∨
      (a = 7 ∧ b = 14 ∧ h = 0) ∨
      (a = 7 ∧ b = 15 ∧ h = 1) ∨
      (a = 8 ∧ b = 16 ∧ h = 0) ∨
      (a = 8 ∧ b = 17 ∧ h = 1) ∨
      (a = 9 ∧ b = 18 ∧ h = 0) := by omega
  have hkCases := bit_cases k hk
  have hjCases := bit_cases j hj
  have hcValue := solve_sum c (10 * (b / 10 + 1)) (2 * b + k) hc
  subst c
  have hzValue := solve_sum z
    (10 * ((2 * b + k - 10 * (b / 10 + 1)) / 10 + 1))
    (2 * b + k - 10 * (b / 10 + 1) + 10) hz
  subst z
  rcases hChoices with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hkCases with rfl | rfl <;>
    rcases hjCases with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
      at hkOuter hjOuter <;>
    cases hkOuter <;> cases hjOuter <;> unfold SecondProfiles <;> decide

/-- Complete physical001 second-column cover on the SAME iterated images.
The final head10 recovers both intermediate outer coefficients. -/
theorem physical001_second_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 2)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 1)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    v 0 = 4 ∧ r 0 = 9 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = 1 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L + 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  change carry v L = 0 at hcV
  change carry r L = 1 at hcR
  change g 0 = 10 at hG
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have huLow : carry u 1 = 0 := by simp only [carry, hu0]
  have huBack := carry_bounded u L hu.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hvBack := carry_bounded v L hv.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hrBack := carry_bounded r L hr.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hv0eq := next_column_no_overflow u L 0 hu.1 hu.2.2.2.1 hcU
  have hv0eq' : v 0 = 4 + carry u (L - 1) := by
    change v 0 + 10 * (carry u (0 + 1) + carry u (L - 0)) =
      2 * u 0 + carry u 0 + carry u (L - 1 - 0) at hv0eq
    simp only [Nat.zero_add, Nat.sub_zero, hcU, huLow,
      show carry u 0 = 0 from rfl, hu0] at hv0eq
    omega
  have hvSmall : v 0 < 10 := by omega
  have hvLow : carry v 1 = 0 := by
    simp only [carry, Nat.add_zero, Nat.div_eq_of_lt hvSmall]
  have hr0eq := next_column_no_overflow v L 0 hv.1 hv.2.2.2.1 hcV
  have hr0eq' : r 0 = 2 * v 0 + carry v (L - 1) := by
    change r 0 + 10 * (carry v (0 + 1) + carry v (L - 0)) =
      2 * v 0 + carry v 0 + carry v (L - 1 - 0) at hr0eq
    simp only [Nat.zero_add, Nat.sub_zero, hcV, hvLow,
      show carry v 0 = 0 from rfl] at hr0eq
    omega
  have hrLowEq : carry r 1 = r 0 / 10 := by
    simp only [carry, Nat.add_zero]
  have hg0eq := next_column_overflow_outer r L hr.1 hcR
  change g 0 + 10 * carry r 1 = r 0 + 1 at hg0eq
  have hr0 : r 0 = 9 := by omega
  have hv0 : v 0 = 4 := by omega
  have huBackZero : carry u (L - 1) = 0 := by omega
  have hvBackOne : carry v (L - 1) = 1 := by omega
  have hrLow : carry r 1 = 0 := by simp only [carry, hr0]
  have hrOuter := (folded_carry_transition r L 0 hr.1 hr.2.2.2.1).2
  have hrBackOne : carry r (L - 1) = 1 := by
    simp only [Nat.sub_zero, hcR, hr0] at hrOuter
    omega
  have huHighEq := (folded_carry_transition u L 1 (by omega) hu.2.2.2.1).2
  have hvHighEq := (folded_carry_transition v L 1 (by omega) hv.2.2.2.1).2
  have hrHighEq := (folded_carry_transition r L 1 (by omega) hr.2.2.2.1).2
  have huHighEq' : 0 = (u 1 + carry u (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega, huBackZero] using huHighEq
  have hvHighEq' : 1 = (v 1 + carry v (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega, hvBackOne] using hvHighEq
  have hrHighEq' : 1 = (r 1 + carry r (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega, hrBackOne] using hrHighEq
  have huBound : u 1 + carry u (L - 2) ≤ 9 := by omega
  have hu2 : carry u 2 = 0 := by
    have hSmall : u 1 < 10 := by omega
    simp only [carry, huLow, Nat.add_zero, Nat.div_eq_of_lt hSmall]
  have hv2 : carry v 2 = v 1 / 10 := by rw [carry, hvLow, Nat.add_zero]
  have hr2 : carry r 2 = r 1 / 10 := by rw [carry, hrLow, Nat.add_zero]
  have hv1eq := next_column_no_overflow u L 1 (by omega) hu.2.2.2.1 hcU
  have hv1eq' : v 1 = 2 * u 1 + carry u (L - 2) := by
    change v 1 + 10 * (carry u 2 + carry u (L - 1)) =
      2 * u 1 + carry u 1 + carry u (L - 1 - 1) at hv1eq
    simpa only [show L - 1 - 1 = L - 2 by omega, hu2, huBackZero,
      huLow, Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hv1eq
  have hr1eq := next_column_no_overflow v L 1 (by omega) hv.2.2.2.1 hcV
  have hr1eq' : r 1 + 10 * (v 1 / 10 + 1) =
      2 * v 1 + carry v (L - 2) := by
    change r 1 + 10 * (carry v 2 + carry v (L - 1)) =
      2 * v 1 + carry v 1 + carry v (L - 1 - 1) at hr1eq
    simpa only [show L - 1 - 1 = L - 2 by omega, hv2, hvBackOne,
      hvLow, Nat.add_zero] using hr1eq
  have hg1eq := next_column_overflow_interior r L 1 (by decide) (by omega)
    hr.2.2.2.1 hcR
  have hg1eq' : g 1 + 10 * (r 1 / 10 + 1) = r 1 + 10 := by
    change g 1 + 10 * (carry r 2 + carry r (L - 1 + 1)) =
      r 1 + r 0 + carry r 1 + carry r (L - 1) at hg1eq
    rw [show L - 1 + 1 = L by omega, hcR, hr2, hr0, hrLow, hrBackOne] at hg1eq
    omega
  have hh := carry_bounded u L hu.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hk := carry_bounded v L hv.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hj := carry_bounded r L hr.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hWU : nextWidth u L = L := by simp only [nextWidth, hcU, if_true]
  have hWV : nextWidth v L = L := by simp only [nextWidth, hcV, if_true]
  have hWR : nextWidth r L = L + 1 := by
    simp only [nextWidth, hcR, Nat.one_ne_zero, if_false]
  exact ⟨hv0, hr0, huBackZero, hvBackOne, hrBackOne, hWU, hWV, hWR,
    scalar_profiles (u 1) (v 1) (r 1) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))
      hh hk hj huBound hv1eq' hvHighEq' hr1eq' hrHighEq' hg1eq'⟩

theorem profile_bounds (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) :
    (a = 4 ∨ a = 7 ∨ a = 8 ∨ a = 9) ∧ (z ≤ 7 ∨ z = 9) := by
  unfold SecondProfiles at hP
  omega

theorem profile_after_head_exclusions (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) (hn2 : z ≠ 2) (hn7 : z ≠ 7) :
    z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 9 := by
  have hb := (profile_bounds a b c z h k j hP).2
  omega

theorem nine_profile (a b c z h k j : Nat)
    (hP : SecondProfiles a b c z h k j) (hz : z = 9) :
    c = 9 ∧ k = 1 ∧ j = 1 ∧
    ((a = 4 ∧ b = 9 ∧ h = 1) ∨ (a = 7 ∧ b = 14 ∧ h = 0)) := by
  unfold SecondProfiles at hP
  omega

#print axioms SecondProfiles
#print axioms physical001_second_profiles
#print axioms profile_bounds
#print axioms profile_after_head_exclusions
#print axioms nine_profile

end P196.Direct196Nongrowth.Earlier001SecondColumn
