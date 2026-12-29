import P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink
import P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
The G3=10/11 lane reuses the accepted public fourth-profile band theorem.
The scalar RefinedFourthScalars witness at (1,4,0) below is only an
auxiliary parameter of that public scalar theorem; it is not a premise or
claim about the actual terminal row. Physical fifth ports use the SAME u,v,r.
The actual original21 ancestor attachment is a separate module. -/
namespace P196.Direct196Nongrowth.Earlier000TenElevenFifth

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.TerminalTenNineNineRefinedFourth
open P196.Direct196Nongrowth.Earlier000TerminalFourthUpstreamLink

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

private theorem thirteen_ten_eleven_core
    (b c g x y z : Nat)
    (hP : FourthNineProfiles 13 b c g x y z)
    (hg : g = 10 ∨ g = 11) :
    b = 7 ∧ c = 15 ∧ x = 1 ∧ y = 0 ∧ z = g - 10 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 6 ≤ b ∧ b ≤ 7 := by omega
  have hbq : (b + 1) / 10 = 0 := by omega
  rw [hbq] at hVR
  have hc : 13 ≤ c ∧ c ≤ 16 := by omega
  have hcq : c / 10 = 1 := by omega
  rw [hcq] at hRG
  rcases hg with h10 | h11 <;> omega

theorem ten_eleven_fourth_ports
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z)
    (hg : g = 10 ∨ g = 11) :
    FourthNineProfiles a b c g x y z ∧
    a = 13 ∧ b = 7 ∧ c = 15 ∧ x = 1 ∧ y = 0 ∧ z = g - 10 := by
  have hRef : RefinedFourthScalars g 1 4 0 :=
    Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr hg⟩)
  have hBand : g = 6 ∨ g = 7 ∨ g = 10 ∨ g = 11 ∨ g = 13 := by
    rcases hg with h10 | h11
    · exact Or.inr (Or.inr (Or.inl h10))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h11)))
  have ha : a = 13 :=
    (terminal_fourth_upstream_link a b c g x y z 1 4 0 hP hRef).2.2.2.1 hBand
  have hP13 : FourthNineProfiles 13 b c g x y z := by
    simpa only [ha] using hP
  exact ⟨hP, ha, thirteen_ten_eleven_core b c g x y z hP13 hg⟩

def TenElevenFifthScalars (a b c rho _x _y _z : Nat) : Prop :=
    (9 ≤ a ∧ a ≤ 13) ∧ b ≤ 8 ∧ c ≤ 17 ∧
    (a + 1) / 10 = 1 ∧ b / 10 = 0 ∧
    (rho = 0 → (a = 9 ∨ a = 10 ∨ a = 11) ∧ c ≤ 9) ∧
    (rho = 1 → (a = 11 ∨ a = 12 ∨ a = 13) ∧
      9 ≤ c ∧ (c + 1) / 10 = 1)

private theorem scalar_fifth_core
    (a b c rho x y z : Nat)
    (ha : a ≤ 13) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (_hB : 0 = (b + y) / 10)
    (hC : rho = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) :
    TenElevenFifthScalars a b c rho x y z := by
  have ha9 : 9 ≤ a := by omega
  have hb8 : b ≤ 8 := by omega
  have hc17 : c ≤ 17 := by omega
  have hLowA : (a + 1) / 10 = 1 := by omega
  have hLowB : b / 10 = 0 := by omega
  refine ⟨⟨ha9, ha⟩, hb8, hc17, hLowA, hLowB, ?_, ?_⟩
  · intro hZero
    have hc9 : c ≤ 9 := by omega
    have ha11 : a ≤ 11 := by omega
    exact ⟨(by omega), hc9⟩
  · intro hOne
    have hc9 : 9 ≤ c := by omega
    have ha11 : 11 ≤ a := by omega
    have hLowC : (c + 1) / 10 = 1 := by omega
    exact ⟨(by omega), hc9, hLowC⟩

theorem ten_eleven_fifth_classification
    (a b c rho x y z : Nat)
    (ha : a ≤ 13) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : rho = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y) :
    TenElevenFifthScalars a b c rho x y z := by
  exact scalar_fifth_core a b c rho x y z ha hx hy hz hA hB hC hAB hBC

def TenElevenFifthResult (u : Nat → Nat) (L g3 g4 : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = g3 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  g3 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  g4 + 10 * (carry r 5 + (g3 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (g3 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)

private theorem active_fifth (L : Nat) (hL : 5 ≤ L) : 4 < L := by omega
private theorem fifth_sub (L : Nat) : L - 1 - 4 = L - 5 := by omega
private theorem next_low_one (a x : Nat) (ha : a ≤ 13) (hx : x ≤ 1)
    (hA : 1 = (a + x) / 10) : (a + 1) / 10 = 1 := by omega
private theorem next_low_zero (b y : Nat)
    (hB : 0 = (b + y) / 10) : b / 10 = 0 := by omega

theorem physical000_ten_eleven_fifth
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L g3)
    (hg : g3 = 10 ∨ g3 = 11) (hUpper : u 4 ≤ 13) :
    FourthNineResult u L g3 ∧
    TenElevenFifthResult u L g3
      (nextColumns (nextColumns (nextColumns u L) L) L 4) := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hSavedFourth := hFourth
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  obtain ⟨_hV2, _hR2, _hBackU3, _hBackV3, _hBackR3,
    hLowU3, hLowV3, hLowR3, hP, _hInputs, _hBound, _hNine⟩ := hFourth
  obtain ⟨_hSaved, hU3, hV3, hR3, hBackU4, hBackV4, hBackR4⟩ :=
    ten_eleven_fourth_ports (u 3) (v 3) (r 3) g3
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hP hg
  have hLowU4 : carry u 4 = 1 := by rw [carry, hU3, hLowU3]
  have hLowV4 : carry v 4 = 0 := by rw [carry, hV3, hLowV3]
  have hLowR4 : carry r 4 = 1 := by rw [carry, hR3, hLowR3]
  have hi : 4 < L := active_fifth L hL
  have hx := carry_bounded u L hu.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hy := carry_bounded v L hv.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hz := carry_bounded r L hr.2.2.1 (L - 5) (Nat.sub_le L 5)
  have hA : 1 = (u 4 + carry u (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackU4] using
      (folded_carry_transition u L 4 hi hu.2.2.2.1).2
  have hB : 0 = (v 4 + carry v (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackV4] using
      (folded_carry_transition v L 4 hi hv.2.2.2.1).2
  have hC : g3 - 10 = (r 4 + carry r (L - 5)) / 10 := by
    simpa only [fifth_sub, hBackR4] using
      (folded_carry_transition r L 4 hi hr.2.2.2.1).2
  have hLowU5 : carry u 5 = 1 := by
    rw [carry, hLowU4]
    exact next_low_one (u 4) (carry u (L - 5)) hUpper hx hA
  have hLowV5 : carry v 5 = 0 := by
    rw [carry, hLowV4, Nat.add_zero]
    exact next_low_zero (v 4) (carry v (L - 5)) hB
  have hAB : v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) := by
    have h := next_column_no_overflow u L 4 hi hu.2.2.2.1 hcU
    change v 4 + 10 * (carry u 5 + carry u (L - 4)) =
      2 * u 4 + carry u 4 + carry u (L - 1 - 4) at h
    simpa only [fifth_sub, hLowU5, hBackU4, hLowU4,
      Nat.reduceAdd, Nat.reduceMul] using h
  have hBC : r 4 = 2 * v 4 + carry v (L - 5) := by
    have h := next_column_no_overflow v L 4 hi hv.2.2.2.1 hcV0
    change r 4 + 10 * (carry v 5 + carry v (L - 4)) =
      2 * v 4 + carry v 4 + carry v (L - 1 - 4) at h
    simpa only [fifth_sub, hLowV5, hBackV4, hLowV4,
      Nat.add_zero, Nat.zero_add, Nat.mul_zero] using h
  have hRG : nextColumns r L 4 + 10 * (carry r 5 + (g3 - 10)) =
      2 * r 4 + 1 + carry r (L - 5) := by
    have h := next_column_no_overflow r L 4 hi hr.2.2.2.1 hcR0
    change nextColumns r L 4 + 10 * (carry r 5 + carry r (L - 4)) =
      2 * r 4 + carry r 4 + carry r (L - 1 - 4) at h
    simpa only [fifth_sub, hBackR4, hLowR4] using h
  obtain ⟨hRange, hVBound, hRBound, _hUQuot, _hVQuot, hZero, hOne⟩ :=
    ten_eleven_fifth_classification (u 4) (v 4) (r 4) (g3 - 10)
      (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))
      hUpper hx hy hz hA hB hC hAB hBC
  have hTen : g3 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9 := by
    intro h10
    exact hZero (by rw [h10])
  have hEleven : g3 = 11 →
      (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧ 9 ≤ r 4 ∧ carry r 5 = 1 := by
    intro h11
    have hSelected := hOne (by rw [h11])
    refine ⟨hSelected.1, hSelected.2.1, ?_⟩
    rw [carry, hLowR4]
    exact hSelected.2.2
  exact ⟨hSavedFourth, hU3, hV3, hR3, hBackU4, hBackV4, hBackR4,
    hLowU4, hLowV4, hLowR4, hLowU5, hLowV5, hRange, hVBound, hRBound,
    hA, hB, hC, hAB, hBC, hRG, hTen, hEleven⟩

#print axioms ten_eleven_fourth_ports
#print axioms ten_eleven_fifth_classification
#print axioms physical000_ten_eleven_fifth
end P196.Direct196Nongrowth.Earlier000TenElevenFifth
