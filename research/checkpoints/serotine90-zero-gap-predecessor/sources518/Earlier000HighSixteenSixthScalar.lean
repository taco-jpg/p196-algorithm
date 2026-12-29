import Std

/-! SOURCE_ONLY_UNCOMPILED. Minimal scalar diagnostic split from bb57b5ff; original public names, definitions, statement, 和 scalar proof are literal. -/
namespace P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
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
    first
    | exact False.elim (Nat.zero_ne_one hR)
    | decide

#print axioms high_sixteen_sixth_profiles
end P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
