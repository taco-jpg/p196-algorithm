import P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor

/-! SOURCE_ONLY_UNCOMPILED.
SAME G8/G5=8 sixth ancestor rows. The A4 minimum-output boundary
is a constant-normalization reuse of the accepted nine boundary theorem. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar

open P196.Direct196Nongrowth.Earlier000SevenBoundaryAncestor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem four_minimum_boundary_source
    (a p x y : Nat) (ha : a ≤ 18) (hp : p ≤ 1) (hx : x ≤ 1)
    (hBack : x = (a + y) / 10)
    (hEmit : 4 = (a + p) % 10 + (4 + 9 * p + x) % 10) :
    a = 9 * x ∧ (a + p) / 10 = x := by
  have hP : p = 0 ∨ p = 1 := by omega
  rcases hP with rfl | rfl
  · have hm : (4 + 9 * 0 + x) % 10 = 4 + x := by omega
    rw [hm] at hEmit
    have hX : x = 0 := by omega
    have hNormalized : 9 = (a + 0) % 10 + (9 + x) % 10 := by
      have hAMod : a % 10 = 0 := by
        omega
      simp only [hX, Nat.add_zero, hAMod, Nat.reduceMod]
    exact nine_boundary_source a 9 0 x y ha hx
      (Or.inl ⟨rfl, rfl, hX⟩) hBack hNormalized
  · have hm : (4 + 9 * 1 + x) % 10 = 3 + x := by omega
    rw [hm] at hEmit
    have hNormalized : 9 = (a + 1) % 10 + (18 + x) % 10 := by
      have h18 : (18 + x) % 10 = 8 + x := by omega
      rw [h18]
      omega
    exact nine_boundary_source a 18 1 x y ha hx
      (Or.inr ⟨rfl, rfl⟩) hBack hNormalized

theorem growing_ten_small_sources
    (q u z y : Nat) (hq : q ≤ 18) (hy : y ≤ 1)
    (hBack : z = (q + y) / 10)
    (hEmit : u = (q + 1) % 10 + z) (hSmall : u ≤ 1) :
    (q = 0 ∧ u = 1 ∧ z = 0) ∨ (q = 9 ∧ u = z ∧ y = z) := by
  have hMod := Nat.mod_add_div (q + 1) 10
  omega

private theorem zero_low_flat_sources
    (s q x : Nat) (hs : s ≤ 10) (hx : x ≤ 1)
    (hQ : q = 0 ∨ q = 9)
    (hBack : 1 = (s + x) / 10)
    (hEmit : q = s % 10 + (s + x) % 10) :
    (q = 0 ∧ s = 10 ∧ x = 0) ∨ (q = 9 ∧ s = 9 ∧ x = 1) := by
  have hM := Nat.mod_add_div s 10
  have hMX := Nat.mod_add_div (s + x) 10
  omega

private theorem one_low_flat_sources
    (s q x : Nat) (hs : s ≤ 18) (hx : x ≤ 1)
    (hQ : q = 0 ∨ q = 9)
    (hBack : 1 = (s + x) / 10)
    (hEmit : q = (s + 1) % 10 + (s + x) % 10) :
    (q = 0 ∧ s = 9 ∧ x = 1) ∨ (q = 9 ∧ s = 14 ∧ x = 0) := by
  have hM := Nat.mod_add_div (s + 1) 10
  have hMX := Nat.mod_add_div (s + x) 10
  omega

def TenEightEightSixthRows (s5 s6 q6 u6 z x y : Nat) : Prop :=
  (s5 = 4 ∧ s6 = 10 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 0) ∨
  (s5 = 4 ∧ s6 = 9 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 9 ∧ q6 = 0 ∧ u6 = 1 ∧ z = 0 ∧ x = 1) ∨
  (s5 = 14 ∧ s6 = 14 ∧ q6 = 9 ∧ u6 = z ∧ y = z ∧ x = 0)

theorem matched_sixth_ancestor_rows
    (s5 s6 q6 u6 p x y z : Nat)
    (hSide : (s5 = 4 ∧ p = 0 ∧ s6 ≤ 10) ∨ (s5 = 14 ∧ p = 1))
    (hs : s6 ≤ 18) (hq : q6 ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1)
    (hSBack : 1 = (s6 + x) / 10)
    (hSQ : q6 = (s6 + p) % 10 + (s6 + x) % 10)
    (hQBack : z = (q6 + y) / 10)
    (hQU : u6 = (q6 + 1) % 10 + z) (hSmall : u6 ≤ 1) :
    TenEightEightSixthRows s5 s6 q6 u6 z x y := by
  have hQ := growing_ten_small_sources q6 u6 z y hq hy hQBack hQU hSmall
  have hQCases : q6 = 0 ∨ q6 = 9 := by
    rcases hQ with h0 | h9
    · exact Or.inl h0.1
    · exact Or.inr h9.1
  rcases hSide with hFour | hFourteen
  · have hFlat := zero_low_flat_sources s6 q6 x hFour.2.2 hx hQCases hSBack
      (by simpa only [hFour.2.1, Nat.add_zero] using hSQ)
    rcases hFlat with hZero | hNine
    · rcases hQ with h0 | h9
      · exact Or.inl ⟨hFour.1, hZero.2.1, hZero.1, h0.2.1, h0.2.2, hZero.2.2⟩
      · have hA := hZero.1
        have hB := h9.1
        omega
    · rcases hQ with h0 | h9
      · have hA := hNine.1
        have hB := h0.1
        omega
      · exact Or.inr (Or.inl ⟨hFour.1, hNine.2.1, hNine.1,
          h9.2.1, h9.2.2, hNine.2.2⟩)
  · have hFlat := one_low_flat_sources s6 q6 x hs hx hQCases hSBack
      (by simpa only [hFourteen.2] using hSQ)
    rcases hFlat with hZero | hNine
    · rcases hQ with h0 | h9
      · exact Or.inr (Or.inr (Or.inl ⟨hFourteen.1, hZero.2.1, hZero.1,
          h0.2.1, h0.2.2, hZero.2.2⟩))
      · have hA := hZero.1
        have hB := h9.1
        omega
    · rcases hQ with h0 | h9
      · have hA := hNine.1
        have hB := h0.1
        omega
      · exact Or.inr (Or.inr (Or.inr ⟨hFourteen.1, hNine.2.1, hNine.1,
          h9.2.1, h9.2.2, hNine.2.2⟩))

#print axioms four_minimum_boundary_source
#print axioms growing_ten_small_sources
#print axioms matched_sixth_ancestor_rows
end P196.Direct196Nongrowth.Earlier000TenEightEightSixthAncestorScalar
