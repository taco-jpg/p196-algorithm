import P196.Direct196Nongrowth.Earlier000NineFourthPhysical
import P196.Direct196Nongrowth.Earlier000HighFourthPorts

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
For the G3=15 branch, a SAME-ancestor lower bound U4>=4 reduces the
fifth state to U4 in {4,9}, V4=9, R4=18, next reverse U/V carries zero,
and G4 in {17,18}. Its actual-history derivation is a separate pending join. -/
namespace P196.Direct196Nongrowth.Earlier000FifteenFifth
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def FifteenFifthEquations (a b c d x y z : Nat) : Prop :=
    x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
    0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
    b + 10 * ((a + 1) / 10) = 2 * a + 1 + x ∧
    c + 10 * (b / 10) = 2 * b + y ∧
    d + 10 * ((c + 1) / 10 + 1) = 2 * c + 1 + z

def FifteenFifthProfile (a b c d x y z : Nat) : Prop :=
    (a = 4 ∨ a = 9) ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    d = 17 + z ∧ (d = 17 ∨ d = 18)

theorem fifteen_fifth_profile
    (a b c d x y z : Nat) (hMin : 4 ≤ a)
    (hP : FifteenFifthEquations a b c d x y z) :
    FifteenFifthEquations a b c d x y z ∧
    FifteenFifthProfile a b c d x y z := by
  refine ⟨hP, ?_⟩
  rcases hP with ⟨hx, hy, hz, hU, hV, _hR, hUV, hVR, hRG⟩
  have ha : a ≤ 9 := by omega
  have hb : b ≤ 9 := by omega
  have hSelected : (a = 4 ∨ a = 9) ∧ b = 9 ∧ x = 0 := by
    by_cases ha9 : a = 9
    · rw [ha9] at hUV
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hUV
      exact ⟨Or.inr ha9, by omega, by omega⟩
    · have haQ : (a + 1) / 10 = 0 := by omega
      rw [haQ] at hUV
      exact ⟨Or.inl (by omega), by omega, by omega⟩
  have hy0 : y = 0 := by
    have hb9 := hSelected.2.1
    rw [hb9] at hV
    omega
  have hc18 : c = 18 := by
    rw [hSelected.2.1, hy0] at hVR
    simp only [Nat.reduceDiv, Nat.reduceMul, Nat.add_zero] at hVR
    exact hVR
  have hd : d = 17 + z := by
    rw [hc18] at hRG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hRG
    omega
  exact ⟨hSelected.1, hSelected.2.1, hc18, hSelected.2.2, hy0, hd, by omega⟩

private theorem fifth_sub (L : Nat) : L - 1 - 4 = L - 5 := by omega

private theorem selected_fifteen
    (u v r : Nat → Nat) (L : Nat)
    (hPorts : HighFourthPorts (u 3) (v 3) (r 3) 15
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) :
    u 3 = 14 ∧ v 3 = 8 ∧ r 3 = 17 ∧
    carry u (L - 4) = 0 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1 := by
  rcases hPorts with h13 | h14 | h15 | h16
  · have := h13.2.2.2.1
    omega
  · have := h14.2.2.2.1
    omega
  · exact ⟨h15.1, h15.2.1, h15.2.2.1, h15.2.2.2.2⟩
  · have := h16.2.2.2.1
    omega

theorem physical000_fifteen_fifth_profile
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L 15)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 15
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)))
    (hMin : 4 ≤ u 4) :
    FourthNineResult u L 15 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 15
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     FifteenFifthEquations (u 4) (v 4) (r 4) (g 4)
       (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
     FifteenFifthProfile (u 4) (v 4) (r 4) (g 4)
       (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  obtain ⟨hU3, hV3, hR3, hBackU4, hBackV4, hBackR4⟩ :=
    selected_fifteen u v r L hPorts
  have hLowU3 : carry u 3 = 0 := hFourth.2.2.2.2.2.1
  have hLowV3 : carry v 3 = 1 := hFourth.2.2.2.2.2.2.1
  have hLowR3 : carry r 3 = 0 := hFourth.2.2.2.2.2.2.2.1
  have hLowU4 : carry u 4 = 1 := by rw [carry, hU3, hLowU3]
  have hLowV4 : carry v 4 = 0 := by rw [carry, hV3, hLowV3]
  have hLowR4 : carry r 4 = 1 := by rw [carry, hR3, hLowR3]
  have hLowU5 : carry u 5 = (u 4 + 1) / 10 := by rw [carry, hLowU4]
  have hLowV5 : carry v 5 = v 4 / 10 := by rw [carry, hLowV4, Nat.add_zero]
  have hLowR5 : carry r 5 = (r 4 + 1) / 10 := by rw [carry, hLowR4]
  have hi : 4 < L := by omega
  have hU : 0 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hV : 0 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hR : 1 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackR4] using
      (folded_carry_transition r L 4 hi hr.2.2.2.1).2
  have hUV : v 4 + 10 * ((u 4 + 1) / 10) =
      2 * u 4 + 1 + carry u (L - 5) := by
    have h := next_column_no_overflow u L 4 hi hu.2.2.2.1 hcU
    change v 4 + 10 * (carry u 5 + carry u (L - 4)) =
      2 * u 4 + carry u 4 + carry u (L - 1 - 4) at h
    simpa only [fifth_sub, hLowU5, hBackU4, hLowU4, Nat.add_zero] using h
  have hVR : r 4 + 10 * (v 4 / 10) =
      2 * v 4 + carry v (L - 5) := by
    have h := next_column_no_overflow v L 4 hi hv.2.2.2.1 hcV
    change r 4 + 10 * (carry v 5 + carry v (L - 4)) =
      2 * v 4 + carry v 4 + carry v (L - 1 - 4) at h
    simpa only [fifth_sub, hLowV5, hBackV4, hLowV4, Nat.add_zero] using h
  have hRG : g 4 + 10 * ((r 4 + 1) / 10 + 1) =
      2 * r 4 + 1 + carry r (L - 5) := by
    have h := next_column_no_overflow r L 4 hi hr.2.2.2.1 hcR
    change g 4 + 10 * (carry r 5 + carry r (L - 4)) =
      2 * r 4 + carry r 4 + carry r (L - 1 - 4) at h
    simpa only [fifth_sub, hLowR5, hBackR4, hLowR4] using h
  have hx := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hz := carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hP : FifteenFifthEquations (u 4) (v 4) (r 4) (g 4)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) :=
    ⟨hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩
  exact ⟨hFourth, hPorts, fifteen_fifth_profile (u 4) (v 4) (r 4) (g 4)
    (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) hMin hP⟩

#print axioms fifteen_fifth_profile
#print axioms physical000_fifteen_fifth_profile
end P196.Direct196Nongrowth.Earlier000FifteenFifth
