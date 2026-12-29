import P196.Direct196Nongrowth.Earlier000NineFourthPhysical

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact converse profiles for the residual G3=9 fourth-column case.
The accepted U3=9 implication and four-value classification are reused.
The other three profiles follow from the original emission equations.
The complete old physical12-input conclusion is retained. -/
namespace P196.Direct196Nongrowth.Earlier000FourthOutputNine
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

def OutputNineProfiles (a b c x y z : Nat) : Prop :=
    (a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)

private theorem last_nine (c z : Nat) (hz : z ≤ 1)
    (hCarry : 1 = (c + z) / 10)
    (hEmit : 9 + 10 * (c / 10 + 1) = 2 * c + z) :
    (c = 9 ∧ z = 1) ∨ (c = 14 ∧ z = 1) := by
  by_cases hLow : c < 10
  · have hQ : c / 10 = 0 := by omega
    rw [hQ] at hEmit
    exact Or.inl ⟨by omega, by omega⟩
  · have hQ : c / 10 = 1 := by omega
    rw [hQ] at hEmit
    exact Or.inr ⟨by omega, by omega⟩

private theorem twelve_nine (b c x y z : Nat)
    (hP : FourthNineProfiles 12 b c 9 x y z) :
    b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, hR, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 4 ≤ b ∧ b ≤ 5 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hc : 9 ≤ c ∧ c ≤ 12 := by omega
  rcases last_nine c z hz hR hRG with ⟨hc9, hz1⟩ | ⟨hc14, hz1⟩
  · exact ⟨by omega, hc9, by omega, by omega, hz1⟩
  · omega

private theorem thirteen_nine (b c x y z : Nat)
    (hP : FourthNineProfiles 13 b c 9 x y z) :
    b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, hR, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 6 ≤ b ∧ b ≤ 7 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hc : 13 ≤ c ∧ c ≤ 16 := by omega
  rcases last_nine c z hz hR hRG with ⟨hc9, hz1⟩ | ⟨hc14, hz1⟩
  · omega
  · exact ⟨by omega, hc14, by omega, by omega, hz1⟩

private theorem fourteen_nine (b c x y z : Nat)
    (hP : FourthNineProfiles 14 b c 9 x y z) :
    b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, hV, hR, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 8 ≤ b ∧ b ≤ 9 := by omega
  by_cases hb9 : b = 9
  · have hy0 : y = 0 := by omega
    have hc9 : c = 9 := by
      rw [hb9, hy0] at hVR
      simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hVR
      omega
    exact ⟨hb9, hc9, by omega, hy0, by omega⟩
  · have hb8 : b = 8 := by omega
    rw [hb8] at hVR
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hVR
    have hc : 17 ≤ c ∧ c ≤ 18 := by omega
    rcases last_nine c z hz hR hRG with hNine | hFourteen
    · omega
    · omega

theorem fourth_output_nine_profiles
    (a b c x y z : Nat)
    (hP : FourthNineProfiles a b c 9 x y z) :
    FourthNineProfiles a b c 9 x y z ∧ OutputNineProfiles a b c x y z := by
  have hClass := fourth_nine_classification a b c 9 x y z hP
  refine ⟨hP, ?_⟩
  unfold OutputNineProfiles
  rcases hClass.1 with hNine | hTwelve | hThirteen | hFourteen
  · have h := hClass.2.2 hNine
    exact Or.inl ⟨hNine, h.1, h.2.1, h.2.2.2⟩
  · subst a
    exact Or.inr (Or.inl ⟨rfl, twelve_nine b c x y z hP⟩)
  · subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl, thirteen_nine b c x y z hP⟩))
  · subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl, fourteen_nine b c x y z hP⟩))

theorem physical000_fourth_output_nine_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 4 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9)
    (hu2 : u 2 = 4)
    (hG2 : nextColumns (nextColumns (nextColumns u L) L) L 2 = 9) :
    (ThirdColumnContract u L ∧
    FourthNineResult u L (nextColumns (nextColumns (nextColumns u L) L) L 3)) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     g 3 = 9 →
       OutputNineProfiles (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hOld := physical000_ten_nine_nine_fourth_profile
    u L hu hL hu0 hcU hcV hcR hG hG1 hu2 hG2
  have hP : FourthNineProfiles (u 3) (v 3) (r 3) (g 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) := by
    rcases hOld.2 with ⟨_, _, _, _, _, _, _, _, hProfile, _, _, _⟩
    exact hProfile
  refine ⟨hOld, ?_⟩
  change g 3 = 9 →
    OutputNineProfiles (u 3) (v 3) (r 3)
      (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))
  intro hNine
  change g 3 = 9 at hNine
  rw [hNine] at hP
  exact (fourth_output_nine_profiles (u 3) (v 3) (r 3)
    (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4)) hP).2

#print axioms fourth_output_nine_profiles
#print axioms physical000_fourth_output_nine_profiles
end P196.Direct196Nongrowth.Earlier000FourthOutputNine
