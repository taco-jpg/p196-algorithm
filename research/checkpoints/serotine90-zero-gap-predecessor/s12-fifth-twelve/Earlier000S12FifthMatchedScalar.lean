import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

/-! SOURCE_ONLY_UNCOMPILED.
Exact fifth-column matching for the retained SAME E -> C -> R -> B history.
The established bit_cases API is reused. No scalar enumeration is performed. -/
namespace P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def MatchedFlatFifthPorts (b r c x y : Nat) : Prop :=
  (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)

def SmallGrowingFifthPorts (c a eps back inner : Nat) : Prop :=
  (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)

private theorem flat_small_emission
    (v a z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : v + 10 * ((a + 1) / 10) = 2 * a + 1 + z)
    (hNine : v ≠ 9) :
    a ≤ 8 ∧ (a + 1) / 10 = 0 ∧ v = 2 * a + 1 + z := by
  have ha : a ≤ 9 := by omega
  by_cases hA9 : a = 9
  · have hz0 : z = 0 := by omega
    rw [hA9, hz0] at hEmit
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hEmit
    exact False.elim (hNine (by omega))
  · have hQ : (a + 1) / 10 = 0 := by omega
    have hE : v = 2 * a + 1 + z := by
      simpa only [hQ, Nat.mul_zero, Nat.add_zero] using hEmit
    exact ⟨by omega, hQ, hE⟩

private theorem four_not_nine (b : Nat)
    (hB : b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16) : b ≠ 9 := by omega

private theorem matched_middle_range (b r x : Nat) (hx : x ≤ 1)
    (hB : b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16)
    (hEq : b = 2 * r + 1 + x) : 5 ≤ r ∧ r ≤ 7 := by omega

private theorem below_eight_not_nine (r : Nat) (hr : r ≤ 7) : r ≠ 9 := by omega

private theorem matched_flat_linear
    (b r c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16)
    (hR : b = 2 * r + 1 + x) (hC : r = 2 * c + 1 + y) :
    MatchedFlatFifthPorts b r c x y := by
  rcases hB with h12 | h14 | h15 | h16
  · exact Or.inl ⟨h12, by omega, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h14, by omega, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h15, by omega, by omega, by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h16, by omega, by omega, by omega, by omega⟩))

theorem flat_four_value_predecessor_profiles
    (b r c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hrBack : 0 = (r + x) / 10)
    (hcBack : 0 = (c + y) / 10)
    (hrEmit : b + 10 * ((r + 1) / 10) = 2 * r + 1 + x)
    (hcEmit : r + 10 * ((c + 1) / 10) = 2 * c + 1 + y)
    (hB : b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16) :
    MatchedFlatFifthPorts b r c x y ∧
    (r + 1) / 10 = 0 ∧ (c + 1) / 10 = 0 := by
  have hR := flat_small_emission b r x hx hrBack hrEmit (four_not_nine b hB)
  have hRange := matched_middle_range b r x hx hB hR.2.2
  have hC := flat_small_emission r c y hy hcBack hcEmit
    (below_eight_not_nine r hRange.2)
  exact ⟨matched_flat_linear b r c x y hx hy hB hR.2.2 hC.2.2, hR.2.1, hC.2.1⟩

private theorem classify_small_growing
    (c a eps back inner : Nat) (ha : a ≤ 18)
    (he : eps ≤ 1) (hf : back ≤ 1) (hz : inner ≤ 1)
    (hBack : back = (a + inner) / 10)
    (hEmit : c = (a + eps) % 10 + (3 + 9 * eps + back) % 10)
    (hSmall : c = 2 ∨ c = 3) :
    SmallGrowingFifthPorts c a eps back inner := by
  have hc : c ≤ 3 := by omega
  rcases bit_cases eps he with hE0 | hE1
  · subst eps
    rcases bit_cases back hf with hF0 | hF1
    · subst back
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMod] at hEmit
      have hA0 : a = 0 := by omega
      exact Or.inl ⟨by omega, hA0, rfl, by omega⟩
    · subst back
      simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hEmit
      exact False.elim (by omega)
  · subst eps
    rcases bit_cases back hf with hF0 | hF1
    · subst back
      simp only [Nat.mul_one, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at hEmit
      by_cases hA9 : a = 9
      · exact Or.inr ⟨hA9, rfl, by omega, by omega, by omega⟩
      · have hA0 : a = 0 := by omega
        exact Or.inl ⟨by omega, hA0, rfl, by omega⟩
    · subst back
      simp only [Nat.mul_one, Nat.reduceAdd, Nat.reduceMod] at hEmit
      have hA9 : a = 9 := by omega
      exact Or.inr ⟨hA9, rfl, by omega, by omega, by omega⟩

private theorem small_growing_values
    (c a eps back inner : Nat)
    (h : SmallGrowingFifthPorts c a eps back inner) : a = 0 ∨ a = 9 := by
  rcases h with hZero | hNine
  · exact Or.inl hZero.2.1
  · exact Or.inr hNine.1

theorem small_growing_fifth_profiles
    (c a eps back inner : Nat) (ha : a ≤ 18)
    (he : eps ≤ 1) (hf : back ≤ 1) (hz : inner ≤ 1)
    (hBack : back = (a + inner) / 10)
    (hEmit : c = (a + eps) % 10 + (3 + 9 * eps + back) % 10)
    (hSmall : c = 2 ∨ c = 3) :
    SmallGrowingFifthPorts c a eps back inner ∧ (a = 0 ∨ a = 9) := by
  have h := classify_small_growing c a eps back inner ha he hf hz hBack hEmit hSmall
  exact ⟨h, small_growing_values c a eps back inner h⟩

#print axioms flat_four_value_predecessor_profiles
#print axioms small_growing_fifth_profiles
end P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
