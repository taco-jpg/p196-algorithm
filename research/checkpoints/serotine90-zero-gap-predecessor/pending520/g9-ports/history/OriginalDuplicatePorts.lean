import P196.Direct196Nongrowth.Earlier000NineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact output-nine alternatives for the existing fourth-profile equations.
The accepted four-input classification and its input-nine conclusion are reused.
These scalar ports are necessary conditions, not actual-orbit realizations. -/
namespace P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def OutputNineFourthPorts (a b c x y z : Nat) : Prop :=
    (a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)

private theorem twelve_output_nine
    (b c x y z : Nat) (hP : FourthNineProfiles 12 b c 9 x y z) :
    b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 4 ≤ b ∧ b ≤ 5 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hC : 9 ≤ c ∧ c ≤ 12 := by omega
  have hC9 : c = 9 := by
    by_cases hNine : c = 9
    · exact hNine
    · have hCQ : c / 10 = 1 := by omega
      rw [hCQ] at hRG
      omega
  rw [hC9] at hRG
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hRG
  exact ⟨by omega, hC9, by omega, by omega, by omega⟩

private theorem thirteen_output_nine
    (b c x y z : Nat) (hP : FourthNineProfiles 13 b c 9 x y z) :
    b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 6 ≤ b ∧ b ≤ 7 := by omega
  have hBQ : (b + 1) / 10 = 0 := by omega
  rw [hBQ] at hVR
  have hC : 13 ≤ c ∧ c ≤ 16 := by omega
  have hCQ : c / 10 = 1 := by omega
  rw [hCQ] at hRG
  have hC14 : c = 14 := by omega
  exact ⟨by omega, hC14, by omega, by omega, by omega⟩

private theorem fourteen_output_nine
    (b c x y z : Nat) (hP : FourthNineProfiles 14 b c 9 x y z) :
    b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1 := by
  rcases hP with ⟨_, hx, hy, hz, _, _, _, hUV, hVR, hRG⟩
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hUV
  have hB : 8 ≤ b ∧ b ≤ 9 := by omega
  have hB9 : b = 9 := by
    by_cases hEight : b = 8
    · have hVR8 := hVR
      simp only [hEight, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hVR8
      have hC : 17 ≤ c ∧ c ≤ 18 := by omega
      have hCQ : c / 10 = 1 := by omega
      rw [hCQ] at hRG
      omega
    · omega
  rw [hB9] at hVR
  simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hVR
  have hC : 9 ≤ c ∧ c ≤ 10 := by omega
  have hC9 : c = 9 := by
    by_cases hNine : c = 9
    · exact hNine
    · have hCQ : c / 10 = 1 := by omega
      rw [hCQ] at hRG
      omega
  rw [hC9] at hRG
  simp only [Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul] at hRG
  exact ⟨hB9, hC9, by omega, by omega, by omega⟩

/-- Preserve the entire supplied scalar profile and all four output-nine arms. -/
theorem output_nine_fourth_ports
    (a b c g x y z : Nat)
    (hP : FourthNineProfiles a b c g x y z) (hNine : g = 9) :
    FourthNineProfiles a b c g x y z ∧ OutputNineFourthPorts a b c x y z := by
  have hClass := fourth_nine_classification a b c g x y z hP
  have hP9 : FourthNineProfiles a b c 9 x y z := by
    simpa only [hNine] using hP
  refine ⟨hP, ?_⟩
  rcases hClass.1 with h9 | h12 | h13 | h14
  · obtain ⟨hb, hc, _hg, hx, hy, hz⟩ := hClass.2.2 h9
    exact Or.inl ⟨h9, hb, hc, hx, hy, hz⟩
  · have hTail := twelve_output_nine b c x y z (by simpa only [h12] using hP9)
    exact Or.inr (Or.inl ⟨h12, hTail⟩)
  · have hTail := thirteen_output_nine b c x y z (by simpa only [h13] using hP9)
    exact Or.inr (Or.inr (Or.inl ⟨h13, hTail⟩))
  · have hTail := fourteen_output_nine b c x y z (by simpa only [h14] using hP9)
    exact Or.inr (Or.inr (Or.inr ⟨h14, hTail⟩))

#print axioms output_nine_fourth_ports
end P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
