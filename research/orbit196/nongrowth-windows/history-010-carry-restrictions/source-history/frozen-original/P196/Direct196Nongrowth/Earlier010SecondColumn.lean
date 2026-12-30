import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Complete necessary second-column constraints for the
earlier010 history. Every intermediate word is the normalized image of the
SAME input. The middle growth changes the width from L to L+1.

The raw domain has L>=2 and no Original24, selected-seed, guard, or tail
restriction. Reflected carries remain free unless a displayed equation or
returned conditional fixes them. The legacy HeadCases intersection is an
external application; its source-only status is not upgraded here.
-/
namespace P196.Direct196Nongrowth.Earlier010SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- Exact factored second-column constraints.
The arguments are U1,V1,R1,G0,G1 and the inward reflected carries
U(L-2),V(L-2),R(L-1). The first two words have width L; R,G have width L+1.
This is a necessary profile, without a realizability converse. -/
def SecondProfiles (x y z a w b k j : Nat) : Prop :=
  x + b ≤ 9 ∧ y ≤ 18 ∧ b ≤ 1 ∧ k ≤ 1 ∧ j ≤ 1 ∧
  y = 2 * x + b ∧
  z + 10 * ((y + 1) / 10) = y + 5 + (y + k) / 10 ∧
  a = 10 + (z + j) / 10 ∧
  w + 10 * (z / 10 + (z + j) / 10) = 2 * z + j

private theorem scalar_v_low
    (v b : Nat) (hb : b ≤ 1) (hv : v = 14 + b) :
    v / 10 = 1 := by omega

private theorem scalar_r_low
    (v r b : Nat) (hb : b ≤ 1) (hv : v = 14 + b)
    (hr : r + 10 = v + 1) :
    r / 10 = 0 := by omega

private theorem scalar_heads
    (v r g b e : Nat) (_hb : b ≤ 1) (_he : e ≤ 1)
    (hv : v = 14 + b) (hr : r + 10 = v + 1)
    (hg : g = 2 * r + e) (hG : g = 10 ∨ g = 11) :
    v = 14 ∧ r = 5 ∧ b = 0 := by omega

private theorem scalar_u_window
    (x b : Nat) (_hx : x ≤ 18) (_hb : b ≤ 1)
    (hback : 0 = (x + b) / 10) :
    x + b ≤ 9 ∧ x / 10 = 0 := by omega

private theorem scalar_growth_reduce
    (z c y h : Nat)
    (he : z + 10 * (c + 1) = y + 14 + 1 + h) :
    z + 10 * c = y + 5 + h := by omega

private theorem scalar_middle
    (y z k : Nat) (hy : y ≤ 18) (hk : k ≤ 1)
    (he : z + 10 * ((y + 1) / 10) = y + 5 + (y + k) / 10) :
    4 ≤ z ∧ z ≤ 14 ∧
    ((y ≤ 8 ∧ z = y + 5) ∨
      (y = 9 ∧ z = 4 + k) ∨
      (10 ≤ y ∧ z + 4 = y)) := by
  by_cases hSmall : y ≤ 8
  · have hLow : (y + 1) / 10 = 0 := by omega
    have hBack : (y + k) / 10 = 0 := by omega
    rw [hLow, hBack] at he
    exact ⟨by omega, by omega, Or.inl ⟨hSmall, by omega⟩⟩
  · by_cases hNine : y = 9
    · subst y
      have hBack : (9 + k) / 10 = k := by omega
      simp only [Nat.reduceAdd, Nat.reduceDiv, hBack] at he
      exact ⟨by omega, by omega, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
    · have hTen : 10 ≤ y := by omega
      have hLow : (y + 1) / 10 = 1 := by omega
      have hBack : (y + k) / 10 = 1 := by omega
      rw [hLow, hBack] at he
      exact ⟨by omega, by omega, Or.inr (Or.inr ⟨hTen, by omega⟩)⟩

private theorem scalar_ten
    (z w j : Nat) (_hj : j ≤ 1) (hz : 4 ≤ z ∧ z ≤ 14)
    (hHead : 10 = 10 + (z + j) / 10)
    (hMap : w + 10 * (z / 10 + (z + j) / 10) = 2 * z + j) :
    8 ≤ w ∧ w ≤ 18 := by
  have hBack : (z + j) / 10 = 0 := by omega
  have hWindow : z + j ≤ 9 := by omega
  have hLow : z / 10 = 0 := by omega
  rw [hLow, hBack] at hMap
  omega

private theorem scalar_eleven
    (z w j : Nat) (hj : j ≤ 1) (hz : 4 ≤ z ∧ z ≤ 14)
    (hHead : 11 = 10 + (z + j) / 10)
    (hMap : w + 10 * (z / 10 + (z + j) / 10) = 2 * z + j) :
    w ≤ 9 := by
  have hBack : (z + j) / 10 = 1 := by omega
  have hLower : 9 ≤ z := by omega
  by_cases hNine : z = 9
  · subst z
    simp only [Nat.reduceDiv, hBack] at hMap
    omega
  · have hTen : 10 ≤ z := by omega
    have hLow : z / 10 = 1 := by omega
    rw [hLow, hBack] at hMap
    omega

private theorem scalar_ten_nine
    (z j : Nat) (hj : j ≤ 1) (_hz : 4 ≤ z)
    (hHead : 10 = 10 + (z + j) / 10)
    (hMap : 9 + 10 * (z / 10 + (z + j) / 10) = 2 * z + j) :
    z = 4 ∧ j = 1 := by
  have hBack : (z + j) / 10 = 0 := by omega
  have hWindow : z + j ≤ 9 := by omega
  have hLow : z / 10 = 0 := by omega
  rw [hLow, hBack] at hMap
  omega

private theorem scalar_middle_four
    (y k : Nat) (hy : y ≤ 18) (hk : k ≤ 1)
    (he : 4 + 10 * ((y + 1) / 10) = y + 5 + (y + k) / 10) :
    y = 9 ∧ k = 0 := by
  have hp := (scalar_middle y 4 k hy hk he).2.2
  rcases hp with hp | hp | hp <;> omega

private theorem scalar_first_nine
    (x b : Nat) (hb : b ≤ 1) (he : 9 = 2 * x + b) :
    x = 4 ∧ b = 1 := by omega

/-- Full physical010 profile, including the exact actual carry ports.
The heads14 and5 are derived from the supplied final head, not assumed.
All arbitrary admissible tails and the boundary L=2 remain in the domain. -/
theorem physical010_second_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 1)
    (hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r (L + 1)
    v 0 = 14 ∧ r 0 = 5 ∧
    carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
    carry v 1 = 1 ∧ carry r 1 = 0 ∧
    carry v 2 = (v 1 + 1) / 10 ∧
    carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
    carry r 2 = r 1 / 10 ∧
    carry r L = (r 1 + carry r (L - 1)) / 10 ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r (L + 1)
  change carry v L = 1 at hcV
  change carry r (L + 1) = 0 at hcR
  change g 0 = 10 ∨ g 0 = 11 at hG
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible (L + 1) r := by
    simpa only [nextWidth, hcV, Nat.one_ne_zero, if_false] using admissible_next v L hv
  have huLow : carry u 1 = 0 := by simp only [carry, hu0]
  have huBackBound : carry u (L - 1) ≤ 1 :=
    carry_bounded u L hu.2.2.1 (L - 1) (Nat.sub_le L 1)
  have hrBackBound : carry r L ≤ 1 :=
    carry_bounded r (L + 1) hr.2.2.1 L (by omega)
  have hv0eq := next_column_no_overflow u L 0 hu.1 hu.2.2.2.1 hcU
  have hv0eq' : v 0 = 14 + carry u (L - 1) := by
    change v 0 + 10 * (carry u (0 + 1) + carry u (L - 0)) =
      2 * u 0 + carry u 0 + carry u (L - 1 - 0) at hv0eq
    simpa only [Nat.zero_add, Nat.sub_zero, hcU, huLow,
      show carry u 0 = 0 from rfl, hu0, Nat.reduceMul, Nat.reduceAdd,
      Nat.mul_zero, Nat.add_zero] using hv0eq
  have hvLow : carry v 1 = 1 := by
    change (v 0 + 0) / 10 = 1
    simpa only [Nat.add_zero] using
      scalar_v_low (v 0) (carry u (L - 1)) huBackBound hv0eq'
  have hr0eq := next_column_overflow_outer v L hv.1 hcV
  have hr0eq' : r 0 + 10 = v 0 + 1 := by
    change r 0 + 10 * carry v 1 = v 0 + 1 at hr0eq
    simpa only [hvLow, Nat.mul_one] using hr0eq
  have hrLow : carry r 1 = 0 := by
    change (r 0 + 0) / 10 = 0
    simpa only [Nat.add_zero] using
      scalar_r_low (v 0) (r 0) (carry u (L - 1)) huBackBound hv0eq' hr0eq'
  have hg0eq := next_column_no_overflow r (L + 1) 0 hr.1 hr.2.2.2.1 hcR
  have hg0eq' : g 0 = 2 * r 0 + carry r L := by
    change g 0 + 10 * (carry r (0 + 1) + carry r (L + 1 - 0)) =
      2 * r 0 + carry r 0 + carry r (L + 1 - 1 - 0) at hg0eq
    simpa only [Nat.zero_add, Nat.sub_zero, Nat.add_sub_cancel, hcR, hrLow,
      show carry r 0 = 0 from rfl, Nat.reduceAdd, Nat.mul_zero,
      Nat.add_zero] using hg0eq
  have hHeads := scalar_heads (v 0) (r 0) (g 0)
    (carry u (L - 1)) (carry r L) huBackBound hrBackBound hv0eq' hr0eq' hg0eq' hG
  have hv0 : v 0 = 14 := hHeads.1
  have hr0 : r 0 = 5 := hHeads.2.1
  have huBack : carry u (L - 1) = 0 := hHeads.2.2
  have hb := carry_bounded u L hu.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hk := carry_bounded v L hv.2.2.1 (L - 2) (Nat.sub_le L 2)
  have hj := carry_bounded r (L + 1) hr.2.2.1 (L - 1) (by omega)
  have huHighEq := (folded_carry_transition u L 1 (by omega) hu.2.2.2.1).2
  have huHighEq' : 0 = (u 1 + carry u (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega, huBack] using huHighEq
  have hUWindow := scalar_u_window (u 1) (carry u (L - 2))
    (hu.2.2.1 1 (by omega)) hb huHighEq'
  have hu2 : carry u 2 = 0 := by
    rw [carry, huLow, Nat.add_zero]
    exact hUWindow.2
  have hv1eq := next_column_no_overflow u L 1 (by omega) hu.2.2.2.1 hcU
  have hv1eq' : v 1 = 2 * u 1 + carry u (L - 2) := by
    change v 1 + 10 * (carry u 2 + carry u (L - 1)) =
      2 * u 1 + carry u 1 + carry u (L - 1 - 1) at hv1eq
    simpa only [show L - 1 - 1 = L - 2 by omega, hu2, huBack, huLow,
      Nat.reduceAdd, Nat.mul_zero, Nat.add_zero] using hv1eq
  have hv2 : carry v 2 = (v 1 + 1) / 10 := by rw [carry, hvLow]
  have hvHighEq := (folded_carry_transition v L 1 (by omega) hv.2.2.2.1).2
  have hvHighEq' : carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega] using hvHighEq
  have hr1eq := next_column_overflow_interior v L 1 (by decide) (by omega)
    hv.2.2.2.1 hcV
  have hr1eq' : r 1 + 10 * ((v 1 + 1) / 10) =
      v 1 + 5 + (v 1 + carry v (L - 2)) / 10 := by
    change r 1 + 10 * (carry v 2 + carry v (L - 1 + 1)) =
      v 1 + v 0 + carry v 1 + carry v (L - 1) at hr1eq
    rw [show L - 1 + 1 = L by omega, hcV, hv2, hv0, hvLow, hvHighEq'] at hr1eq
    exact scalar_growth_reduce (r 1) ((v 1 + 1) / 10)
      (v 1) ((v 1 + carry v (L - 2)) / 10) hr1eq
  have hr2 : carry r 2 = r 1 / 10 := by rw [carry, hrLow, Nat.add_zero]
  have hrHighEq := (folded_carry_transition r (L + 1) 1 (by omega) hr.2.2.2.1).2
  have hrHighEq' : carry r L = (r 1 + carry r (L - 1)) / 10 := by
    simpa only [Nat.add_sub_cancel] using hrHighEq
  have hg0eq'' : g 0 = 10 + (r 1 + carry r (L - 1)) / 10 := by
    simpa only [hr0, Nat.reduceMul, hrHighEq'] using hg0eq'
  have hg1eq := next_column_no_overflow r (L + 1) 1 (by omega) hr.2.2.2.1 hcR
  have hg1eq' : g 1 + 10 * (r 1 / 10 + (r 1 + carry r (L - 1)) / 10) =
      2 * r 1 + carry r (L - 1) := by
    change g 1 + 10 * (carry r 2 + carry r (L + 1 - 1)) =
      2 * r 1 + carry r 1 + carry r (L + 1 - 1 - 1) at hg1eq
    simpa only [Nat.add_sub_cancel, hr2, hrLow, hrHighEq', Nat.add_zero] using hg1eq
  exact ⟨hv0, hr0, huLow, hu2, huBack, hvLow, hrLow, hv2, hvHighEq',
    hr2, hrHighEq', hUWindow.1, hv.2.2.1 1 (by omega), hb, hk, hj,
    hv1eq', hr1eq', hg0eq'', hg1eq'⟩

/-- Complete factored middle-column alternatives, retaining all three phases. -/
theorem middle_profile
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) :
    4 ≤ z ∧ z ≤ 14 ∧
    ((y ≤ 8 ∧ z = y + 5) ∨
      (y = 9 ∧ z = 4 + k) ∨
      (10 ≤ y ∧ z + 4 = y)) := by
  rcases hP with ⟨_, hy, _, hk, _, _, hMiddle, _, _⟩
  exact scalar_middle y z k hy hk hMiddle

/-- The ten-headed physical010 arm retains every second column from8 to18
that satisfies the exact factored profile; no legacy head exclusions enter. -/
theorem ten_profile
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) (ha : a = 10) :
    8 ≤ w ∧ w ≤ 18 := by
  have hMiddle := middle_profile x y z a w b k j hP
  rcases hP with ⟨_, _, _, _, hj, _, _, hHead, hMap⟩
  rw [ha] at hHead
  exact scalar_ten z w j hj ⟨hMiddle.1, hMiddle.2.1⟩ hHead hMap

/-- The eleven-headed physical010 arm has second column at most9. -/
theorem eleven_profile
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j) (ha : a = 11) :
    w ≤ 9 := by
  have hMiddle := middle_profile x y z a w b k j hP
  rcases hP with ⟨_, _, _, _, hj, _, _, hHead, hMap⟩
  rw [ha] at hHead
  exact scalar_eleven z w j hj ⟨hMiddle.1, hMiddle.2.1⟩ hHead hMap

/-- Exact ten/nine conditional ports. The final three quotient equalities
are the actual lowV2,backV1,lowR2 ports of physical010_second_profiles. -/
theorem ten_nine_profile
    (x y z a w b k j : Nat)
    (hP : SecondProfiles x y z a w b k j)
    (ha : a = 10) (hw : w = 9) :
    x = 4 ∧ y = 9 ∧ z = 4 ∧ b = 1 ∧ k = 0 ∧ j = 1 ∧
    (y + 1) / 10 = 1 ∧ (y + k) / 10 = 0 ∧ z / 10 = 0 := by
  have hMiddle := middle_profile x y z a w b k j hP
  rcases hP with ⟨_, hy, hb, hk, hj, hFirst, hGrowth, hHead, hMap⟩
  rw [ha] at hHead
  rw [hw] at hMap
  have hLast := scalar_ten_nine z j hj hMiddle.1 hHead hMap
  have hz : z = 4 := hLast.1
  have hj1 : j = 1 := hLast.2
  rw [hz] at hGrowth
  have hMid := scalar_middle_four y k hy hk hGrowth
  have hy9 : y = 9 := hMid.1
  have hk0 : k = 0 := hMid.2
  rw [hy9] at hFirst
  have hStart := scalar_first_nine x b hb hFirst
  refine ⟨hStart.1, hy9, hz, hStart.2, hk0, hj1, ?_, ?_, ?_⟩
  · simp only [hy9, Nat.reduceAdd, Nat.reduceDiv]
  · simp only [hy9, hk0, Nat.reduceAdd, Nat.reduceDiv]
  · simp only [hz, Nat.reduceDiv]

#print axioms physical010_second_profiles
#print axioms middle_profile
#print axioms ten_profile
#print axioms eleven_profile
#print axioms ten_nine_profile

end P196.Direct196Nongrowth.Earlier010SecondColumn
