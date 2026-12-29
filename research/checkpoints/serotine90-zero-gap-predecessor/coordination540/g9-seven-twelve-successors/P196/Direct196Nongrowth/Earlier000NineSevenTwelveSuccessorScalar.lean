import P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar

/-! SOURCE_ONLY_UNCOMPILED.
Narrow successors of the retained G9 U6/Q6/S6=7/12/15 row.
The lower-two classifier reuses the existing lower-three endpoint.
The physical consumer must retain the original Q→U clock and all actual carries. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar

open P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

def SevenTwelveSuccessorRows (q s z e : Nat) : Prop :=
  (q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
  (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)

theorem zero_reverse_lower_two
    (a b c x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA2 : 2 ≤ a)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 0 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) :
    (a = 2 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0) := by
  by_cases hA3 : 3 ≤ a
  · exact Or.inr (zero_reverse_lower_three a b c x y z hx hy hz hA3
      hAReverse hBReverse hCReverse hAB hBC)
  · have hA : a = 2 := by omega
    have hTwoX : (2 + x) % 10 = 2 + x :=
      Nat.mod_eq_of_lt (by omega)
    have hB : b = 4 + x := by
      have h := hAB
      simp only [hA, Nat.reduceMod, hTwoX] at h
      omega
    have hCZ : c + z < 10 := by omega
    have hX : x = 0 := by
      by_cases hX : x = 0
      · exact hX
      · have hX1 : x = 1 := by omega
        have hB5 : b = 5 := by omega
        have hFiveY : (5 + y) % 10 = 5 + y :=
          Nat.mod_eq_of_lt (by omega)
        have hC : c = 11 + y := by
          have h := hBC
          simp only [hB5, Nat.reduceAdd, Nat.reduceMod, hFiveY] at h
          omega
        omega
    have hB4 : b = 4 := by omega
    have hFourY : (4 + y) % 10 = 4 + y :=
      Nat.mod_eq_of_lt (by omega)
    have hC : c = 9 + y := by
      have h := hBC
      simp only [hB4, Nat.reduceAdd, Nat.reduceMod, hFourY] at h
      omega
    exact Or.inl ⟨hA, hB4, by omega, hX, by omega, by omega⟩

theorem twelve_emits_two_nine_seed
    (a x y : Nat) (hx : x ≤ 1)
    (hReverse : x = (a + y) / 10)
    (hOutput : 2 = (a + 1) % 10 + (12 + x) % 10) :
    a = 9 ∧ x = 0 ∧ y = 0 ∧ (a + 1) / 10 = 1 := by
  have hDelay : (12 + x) % 10 = 2 + x := by omega
  rw [hDelay] at hOutput
  have hX : x = 0 := by omega
  have hA : a = 9 := by omega
  have hY : y = 0 := by omega
  exact ⟨hA, hX, hY, by simp only [hA, Nat.reduceAdd, Nat.reduceDiv]⟩

theorem fifteen_flat_one_ten_sources
    (s q z e : Nat) (hs : s ≤ 18) (hz : z ≤ 1) (he : e ≤ 1)
    (hBack : 1 = (s + e) / 10)
    (hQ : q = 1 + 9 * z)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    SevenTwelveSuccessorRows q s z e := by
  change (q = 1 ∧ s = 10 ∧ z = 0 ∧ e = 0) ∨
    (q = 10 ∧ s = 14 ∧ z = 1 ∧ e = 1)
  have hS9 : 9 ≤ s := by omega
  have hNoNine : s ≠ 9 := by
    intro hNine
    have hE1 : e = 1 := by omega
    have hQ0 : q = 0 := by
      simpa only [hNine, hE1, Nat.reduceAdd, Nat.reduceMod] using hEmit
    omega
  have hS10 : 10 ≤ s := by omega
  have hFirstQ : (s + 1) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (s + 1) 10
  have hm2 := Nat.mod_add_div (s + e) 10
  have hLinear : q + 20 = 2 * s + 1 + e := by omega
  have hZCases : z = 0 ∨ z = 1 := by omega
  rcases hZCases with hZ0 | hZ1
  · exact Or.inl ⟨by omega, by omega, hZ0, by omega⟩
  · exact Or.inr ⟨by omega, by omega, hZ1, by omega⟩

#print axioms zero_reverse_lower_two
#print axioms twelve_emits_two_nine_seed
#print axioms fifteen_flat_one_ten_sources
end P196.Direct196Nongrowth.Earlier000NineSevenTwelveSuccessorScalar
