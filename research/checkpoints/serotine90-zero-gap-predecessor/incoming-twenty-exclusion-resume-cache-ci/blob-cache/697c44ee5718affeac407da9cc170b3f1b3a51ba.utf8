import P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Exact fifth-column restrictions for the terminal high16 fourth state.
The supplied U4>=5 comes from the SAME S12 ancestor history.
No tuple enumeration or independently selected inward carries. -/
namespace P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def HighSixteenFifthResult (a b c g x y z : Nat) : Prop :=
    (a = 5 ∨ a = 6 ∨ a = 9) ∧
    2 ≤ c ∧ 5 ≤ g ∧ g ≤ 18 ∧
    (a = 5 → b = 11 + x ∧ c = 2 + 2 * x + y ∧
      g = 5 + 4 * x + 2 * y + z) ∧
    (a = 6 → b = 13 + x ∧ c = 6 + 2 * x + y) ∧
    (a = 9 → b = 9 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0)

private theorem sixteen_fifth_core
    (a b c g x y z : Nat)
    (hLower : 5 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    HighSixteenFifthResult a b c g x y z := by
  have haUpper : a ≤ 9 := by omega
  have hbUpper : b ≤ 19 := by omega
  have hcUpper : c ≤ 9 := by omega
  have hGRange := zero_back_low_one_output c g z hz hC hCG
  have hNine : a = 9 →
      b = 9 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 := by
    intro ha9
    have hx0 : x = 0 := by omega
    have hb9 : b = 9 := by
      have h := hAB
      rw [ha9, hx0] at h
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h
      omega
    have hy1 : y = 1 := by omega
    have hc9 : c = 9 := by
      have h := hBC
      rw [hb9, hy1] at h
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h
      omega
    have hz0 : z = 0 := by omega
    have hg9 : g = 9 := by
      have h := hCG
      rw [hc9, hz0] at h
      simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h
      omega
    exact ⟨hb9, hc9, hg9, hx0, hy1, hz0⟩
  by_cases ha9 : a = 9
  · have h := hNine ha9
    refine ⟨Or.inr (Or.inr ha9), ?_, ?_, hGRange.2, ?_, ?_, hNine⟩
    · have hc9 := h.2.1
      omega
    · have hg9 := h.2.2.1
      omega
    · intro ha5
      omega
    · intro ha6
      omega
  · have hAQ : (a + 1) / 10 = 0 := by omega
    have hFirst := hAB
    rw [hAQ] at hFirst
    have hbLower : 11 ≤ b := by omega
    have hBQ : b / 10 = 1 := by omega
    have hSecond := hBC
    rw [hBQ] at hSecond
    have haSix : a ≤ 6 := by omega
    have hcLower : 2 ≤ c := by omega
    have hGLower : 5 ≤ g := by
      by_cases hc9 : c = 9
      · have hz0 : z = 0 := by omega
        have h := hCG
        rw [hc9, hz0] at h
        simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h
        omega
      · have hCQ : (c + 1) / 10 = 0 := by omega
        have h := hCG
        rw [hCQ] at h
        omega
    have hChoices : a = 5 ∨ a = 6 ∨ a = 9 := by omega
    refine ⟨hChoices, hcLower, hGLower, hGRange.2, ?_, ?_, hNine⟩
    · intro ha5
      have hb : b = 11 + x := by omega
      have hc : c = 2 + 2 * x + y := by omega
      have hCQ : (c + 1) / 10 = 0 := by omega
      have h := hCG
      rw [hCQ] at h
      exact ⟨hb, hc, by omega⟩
    · intro ha6
      exact ⟨by omega, by omega⟩

theorem high_sixteen_fifth_profiles
    (a b c g x y z : Nat)
    (hLower : 5 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    HighSixteenFifthResult a b c g x y z := by
  exact sixteen_fifth_core a b c g x y z hLower hx hy hz hA hB hC hAB hBC hCG

#print axioms high_sixteen_fifth_profiles
end P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
