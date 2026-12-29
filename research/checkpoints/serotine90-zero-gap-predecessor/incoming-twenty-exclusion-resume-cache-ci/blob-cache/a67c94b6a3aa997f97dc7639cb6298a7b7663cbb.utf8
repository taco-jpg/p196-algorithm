import P196.Direct196Nongrowth.Earlier000NineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact inward fourth-column states selected by the terminal D2=1 match.
The supplied fourth-profile equations are reused symbolically.
No tuple search or prior ancestry reconstruction is performed. -/
namespace P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

def HighFourthPorts (a b c g x y z : Nat) : Prop :=
    (a = 13 ∧ b = 7 ∧ c = 16 ∧ g = 13 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 8 ∧ c = 17 ∧ g = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (a = 14 ∧ b = 8 ∧ c = 17 ∧ g = 15 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 14 ∧ b = 8 ∧ c = 18 ∧ g = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0)

private theorem thirteen_exact (b c x y z : Nat)
    (hP : FourthNineProfiles 13 b c 13 x y z) :
    b = 7 ∧ c = 16 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 6 ≤ b ∧ b ≤ 7 := by omega
  have hbq : (b + 1) / 10 = 0 := by omega
  rw [hbq] at hVR
  have hc : 13 ≤ c ∧ c ≤ 16 := by omega
  have hcq : c / 10 = 1 := by omega
  rw [hcq] at hRG
  omega

private theorem fourteen_formula (b c g x y z : Nat)
    (hP : FourthNineProfiles 14 b c g x y z) (hg : 14 ≤ g) :
    b = 8 ∧ c = 17 + y ∧ x = 0 ∧ g = 14 + 2 * y + z := by
  rcases hP with ⟨_, hx, hy, hz, _, hV, hR, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hb : 8 ≤ b ∧ b ≤ 9 := by omega
  have hb8 : b = 8 := by
    by_cases hb9 : b = 9
    · have hy0 : y = 0 := by omega
      have hc9 : c = 9 := by
        rw [hb9, hy0] at hVR
        simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hVR
        omega
      have hz1 : z = 1 := by omega
      rw [hc9, hz1] at hRG
      simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hRG
      omega
    · omega
  have hx0 : x = 0 := by omega
  have hc : c = 17 + y := by
    rw [hb8] at hVR
    simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hVR
    omega
  have hcq : c / 10 = 1 := by omega
  rw [hcq] at hRG
  exact ⟨hb8, hc, hx0, by omega⟩

private theorem fourteen_exact_cases (b c g x y z : Nat)
    (hP : FourthNineProfiles 14 b c g x y z)
    (hG : g = 14 ∨ g = 15 ∨ g = 16) :
    (b = 8 ∧ c = 17 ∧ g = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (b = 8 ∧ c = 17 ∧ g = 15 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (b = 8 ∧ c = 18 ∧ g = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0) := by
  have hg : 14 ≤ g := by omega
  obtain ⟨hB, hC, hX, hFormula⟩ := fourteen_formula b c g x y z hP hg
  have hY := hP.2.2.1
  have hZ := hP.2.2.2.1
  rcases hG with h14 | h15 | h16
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (by omega))

theorem selected_high_fourth_ports
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z)
    (hMatch : (a = 13 ∧ g = 13) ∨
      (a = 14 ∧ (g = 14 ∨ g = 15 ∨ g = 16))) :
    FourthNineProfiles a b c g x y z ∧
    ((a = 13 ∧ g = 13) ∨ (a = 14 ∧ (g = 14 ∨ g = 15 ∨ g = 16))) ∧
    HighFourthPorts a b c g x y z := by
  refine ⟨hP, hMatch, ?_⟩
  unfold HighFourthPorts
  rcases hMatch with ⟨rfl, rfl⟩ | ⟨rfl, hG⟩
  · have h := thirteen_exact b c x y z hP
    exact Or.inl ⟨rfl, h.1, h.2.1, rfl, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rcases fourteen_exact_cases b c g x y z hP hG with h14 | h15 | h16
    · exact Or.inr (Or.inl ⟨rfl, h14⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, h15⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h16⟩))

#print axioms selected_high_fourth_ports
end P196.Direct196Nongrowth.Earlier000HighFourthPorts
