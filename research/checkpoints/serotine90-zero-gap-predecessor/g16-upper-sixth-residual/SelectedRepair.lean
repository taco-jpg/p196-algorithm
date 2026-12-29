import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
The surviving high16 upper chain at index5. These are the original upper
U/V/R/G rows, not the older S12 predecessors before B. -/
namespace P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def HighSixteenSixthEquations (u v r g x y z : Nat) : Prop :=
  x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ (u = 6 ∨ u = 7) ∧
  0 = (r+z)/10 ∧
  v = (u+1)%10 + (u+x)%10 ∧
  r = v%10 + (v+y)%10 ∧
  g = (r+1)%10 + (r+z)%10

def HighSixteenSixthProfiles (u v r g x y z : Nat) : Prop :=
  u = 6 ∧
  ((v = 13 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
   (v = 13 ∧ r = 6 ∧ g = 14 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
   (v = 13 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
   (v = 13 ∧ r = 7 ∧ g = 16 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
   (v = 14 ∧ r = 8 ∧ g = 17 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (v = 14 ∧ r = 8 ∧ g = 18 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
   (v = 14 ∧ r = 9 ∧ g = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0))

/-- The original reflected R port removes U5=7 and leaves exactly seven correlated cases. -/
theorem high_sixteen_sixth_profiles
    (u v r g x y z : Nat)
    (hE : HighSixteenSixthEquations u v r g x y z) :
    HighSixteenSixthEquations u v r g x y z ∧
    HighSixteenSixthProfiles u v r g x y z := by
  refine ⟨hE,?_⟩
  obtain ⟨hx,hy,hz,hU,hR,hUV,hVR,hRG⟩ := hE
  have hxCases : x = 0 ∨ x = 1 := by omega
  have hyCases : y = 0 ∨ y = 1 := by omega
  have hzCases : z = 0 ∨ z = 1 := by omega
  unfold HighSixteenSixthProfiles
  rcases hU with rfl | rfl <;>
    rcases hxCases with rfl | rfl <;>
    rcases hyCases with rfl | rfl <;>
    rcases hzCases with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hUV <;>
    subst v <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hVR <;>
    subst r <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hRG <;>
    subst g <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv] at hR <;>
    omega

/-- The physical SAME U/V/R/G chain retains all three reflected sixth carry bits. -/
theorem physical_high_sixteen_sixth_residual
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hLowU : carry u 5 = 1)
    (hLowV : carry (nextColumns u L) 5 = 0)
    (hLowR : carry (nextColumns (nextColumns u L) L) 5 = 1)
    (hBackR : carry (nextColumns (nextColumns u L) L) (L-5) = 0)
    (hRange : u 5 = 6 ∨ u 5 = 7) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    HighSixteenSixthEquations (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    HighSixteenSixthProfiles (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    carry u 6 = 0 ∧ carry v 6 = 1 ∧
    carry u (L-5) = 0 ∧ carry v (L-5) = 1 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV' : carry v L = 0 := hcV
  have hcR' : carry r L = 0 := hcR
  have hLowV' : carry v 5 = 0 := hLowV
  have hLowR' : carry r 5 = 1 := hLowR
  have hBackR' : carry r (L-5) = 0 := hBackR
  have hv : Admissible L v := by
    simpa only [nextWidth,hcU,if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth,hcV',if_true] using admissible_next v L hv
  have hi : 5 < L := by omega
  have hx := carry_bounded u L hu.2.2.1 (L-6) (Nat.sub_le L 6)
  have hy := carry_bounded v L hv.2.2.1 (L-6) (Nat.sub_le L 6)
  have hz := carry_bounded r L hr.2.2.1 (L-6) (Nat.sub_le L 6)
  have hR : 0 = (r 5+carry r (L-6))/10 := by
    have hh := (folded_carry_transition r L 5 hi hr.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd,hBackR'] using hh
  have hUV : v 5 = (u 5+1)%10 + (u 5+carry u (L-6))%10 := by
    have hh := folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowU] using hh
  have hVR : r 5 = (v 5)%10 + (v 5+carry v (L-6))%10 := by
    have hh := folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV'
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowV',Nat.add_zero] using hh
  have hRG : g 5 = (r 5+1)%10 + (r 5+carry r (L-6))%10 := by
    have hh := folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR'
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowR'] using hh
  have hEq : HighSixteenSixthEquations (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) :=
    ⟨hx,hy,hz,hRange,hR,hUV,hVR,hRG⟩
  have hSelected := high_sixteen_sixth_profiles
    (u 5) (v 5) (r 5) (g 5) (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) hEq
  have hU5 : u 5 = 6 := hSelected.2.1
  have hVRange : v 5 = 13 ∨ v 5 = 14 := by
    rcases hSelected.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl h1.1
    · exact Or.inl h2.1
    · exact Or.inl h3.1
    · exact Or.inl h4.1
    · exact Or.inr h5.1
    · exact Or.inr h6.1
    · exact Or.inr h7.1
  have hLowU6 : carry u 6 = 0 := by
    change (u 5+carry u 5)/10 = 0
    rw [hU5,hLowU]
  have hLowV6 : carry v 6 = 1 := by
    change (v 5+carry v 5)/10 = 1
    rw [hLowV']
    rcases hVRange with h13 | h14 <;> omega
  have hBackU5 : carry u (L-5) = 0 := by
    have hh := (folded_carry_transition u L 5 hi hu.2.2.2.1).2
    simp only [Nat.sub_sub,Nat.reduceAdd,hU5] at hh
    omega
  have hBackV5 : carry v (L-5) = 1 := by
    have hh := (folded_carry_transition v L 5 hi hv.2.2.2.1).2
    simp only [Nat.sub_sub,Nat.reduceAdd] at hh
    rcases hVRange with h13 | h14 <;> omega
  exact ⟨hSelected.1,hSelected.2,hLowU6,hLowV6,hBackU5,hBackV5⟩

#print axioms high_sixteen_sixth_profiles
#print axioms physical_high_sixteen_sixth_residual
end P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
