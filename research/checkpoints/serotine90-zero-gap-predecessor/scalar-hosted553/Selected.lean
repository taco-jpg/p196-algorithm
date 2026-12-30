import Std

/-! SOURCE_ONLY_UNCOMPILED.
SAME G8/G5=8 ancestor arithmetic. The one-output arm will be excluded
using the original older B->S lower bound at the next active column. -/
namespace P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

def TenEightEightAncestorFifthCases
    (q4 s4 q5 s5 x y : Nat) : Prop :=
  (q4 = 7 ∧ s4 = 13 ∧ q5 = 10 ∧ s5 = 4 ∧ x = 1 ∧ y = 1) ∨
  (q4 = 16 ∧ s4 = 17 ∧ q5 = 1 ∧ s5 = 10 ∧ x = 0 ∧ y = 0) ∨
  (q4 = 16 ∧ s4 = 17 ∧ q5 = 10 ∧ s5 = 14 ∧ x = 1 ∧ y = 1)

private theorem zero_back_one_ten_source
    (s x y : Nat) (hs : 3 ≤ s) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 0 = (s + y) / 10)
    (hEmit : 1 + 9 * x = (s + 1) % 10 + (s + y) % 10) :
    s = 4 ∧ x = 1 ∧ y = 1 := by
  have hUpper : s + y ≤ 9 := by omega
  have hMod2 : (s + y) % 10 = s + y :=
    Nat.mod_eq_of_lt (by omega)
  by_cases hNine : s = 9
  · have hY0 : y = 0 := by omega
    simp only [hNine, hY0, Nat.add_zero, Nat.reduceAdd,
      Nat.reduceMod] at hEmit
    omega
  · have hSmall : s ≤ 8 := by omega
    have hMod1 : (s + 1) % 10 = s + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [hMod1, hMod2] at hEmit
    have hX1 : x = 1 := by omega
    have hY1 : y = 1 := by omega
    exact ⟨by omega, hX1, hY1⟩

private theorem one_back_one_ten_sources
    (s x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 1 = (s + y) / 10)
    (hEmit : 1 + 9 * x = (s + 1) % 10 + (s + y) % 10) :
    (s = 10 ∧ x = 0 ∧ y = 0) ∨ (s = 14 ∧ x = 1 ∧ y = 1) := by
  have hLower : 10 ≤ s + y := by omega
  have hUpper : s + y ≤ 19 := by omega
  by_cases hSmall : s ≤ 8
  · omega
  · by_cases hNine : s = 9
    · have hY1 : y = 1 := by omega
      simp only [hNine, hY1, Nat.reduceAdd, Nat.reduceMod] at hEmit
      omega
    · by_cases hMiddle : s ≤ 18
      · have hTen : 10 ≤ s := by omega
        have hDiv1 : (s + 1) / 10 = 1 := by omega
        have hm1 := Nat.mod_add_div (s + 1) 10
        have hm2 := Nat.mod_add_div (s + y) 10
        rw [hDiv1, Nat.mul_one] at hm1
        rw [hBack.symm, Nat.mul_one] at hm2
        have hBits : x = 0 ∨ x = 1 := by omega
        rcases hBits with hX0 | hX1
        · exact Or.inl ⟨by omega, hX0, by omega⟩
        · exact Or.inr ⟨by omega, hX1, by omega⟩
      · have hNineteen : s = 19 := by omega
        have hY0 : y = 0 := by omega
        simp only [hNineteen, hY0, Nat.add_zero, Nat.reduceAdd,
          Nat.reduceMod] at hEmit
        omega

theorem flat_one_ten_ancestor_sources
    (q4 s4 q5 s5 p x y : Nat)
    (hFourth : (q4 = 7 ∧ s4 = 13 ∧ p = 0) ∨
      (q4 = 16 ∧ s4 = 17 ∧ p = 1))
    (hLower : s4 ≤ s5 + 10) (hx : x ≤ 1) (hy : y ≤ 1)
    (hQ5 : q5 = 1 + 9 * x)
    (hBack : p = (s5 + y) / 10)
    (hEmit : q5 = (s5 + 1) % 10 + (s5 + y) % 10) :
    TenEightEightAncestorFifthCases q4 s4 q5 s5 x y := by
  rcases hFourth with ⟨hQ4, hS4, hP⟩ | ⟨hQ4, hS4, hP⟩
  · have hThree : 3 ≤ s5 := by omega
    have h := zero_back_one_ten_source s5 x y hThree hx hy
      (hP.symm.trans hBack) (hQ5.symm.trans hEmit)
    have hTen : q5 = 10 := by
      rw [hQ5, h.2.1]
    exact Or.inl ⟨hQ4, hS4, hTen, h.1, h.2.1, h.2.2⟩
  · have h := one_back_one_ten_sources s5 x y hx hy
      (hP.symm.trans hBack) (hQ5.symm.trans hEmit)
    rcases h with hOne | hTen
    · have hQOne : q5 = 1 := by
        rw [hQ5, hOne.2.1]
      exact Or.inr (Or.inl ⟨hQ4, hS4, hQOne, hOne.1,
        hOne.2.1, hOne.2.2⟩)
    · have hQTen : q5 = 10 := by
        rw [hQ5, hTen.2.1]
      exact Or.inr (Or.inr ⟨hQ4, hS4, hQTen, hTen.1,
        hTen.2.1, hTen.2.2⟩)

private theorem flat_one_positive_bounds
    (s q x : Nat) (hs : 1 ≤ s) (hx : x ≤ 1)
    (hBack : 0 = (s + x) / 10)
    (hEmit : q = (s + 1) % 10 + (s + x) % 10) :
    3 ≤ q ∧ q ≤ 18 := by
  have hs9 : s ≤ 9 := by omega
  by_cases hSmall : s ≤ 8
  · have hMod1 : (s + 1) % 10 = s + 1 := Nat.mod_eq_of_lt (by omega)
    have hMod2 : (s + x) % 10 = s + x := Nat.mod_eq_of_lt (by omega)
    rw [hMod1, hMod2] at hEmit
    omega
  · have hS : s = 9 := by omega
    have hX : x = 0 := by omega
    have hQ : q = 9 := by
      simpa only [hS, hX, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hEmit
    exact ⟨by omega, by omega⟩

private theorem one_delay_lower_two
    (q u y : Nat) (hq : 3 ≤ q) (hq18 : q ≤ 18) (hy : y ≤ 1)
    (hEmit : u = q % 10 + (1 + (q + y) / 10) % 10) :
    2 ≤ u := by
  have hDiv : (q + y) / 10 ≤ 1 := by omega
  have hDelay : (1 + (q + y) / 10) % 10 = 1 + (q + y) / 10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hDelay] at hEmit
  by_cases hSmall : q ≤ 9
  · have hMod : q % 10 = q := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hEmit
    omega
  · have hQDiv : q / 10 = 1 := by omega
    have hBackDiv : (q + y) / 10 = 1 := by omega
    have hMod := Nat.mod_add_div q 10
    omega

theorem flat_one_then_growing_one_lower_two
    (s q u x y : Nat) (hs : 1 ≤ s) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 0 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQU : u = q % 10 + (1 + (q + y) / 10) % 10) :
    2 ≤ u := by
  have h := flat_one_positive_bounds s q x hs hx hBack hSQ
  exact one_delay_lower_two q u y h.1 h.2 hy hQU

#print axioms flat_one_ten_ancestor_sources
#print axioms flat_one_then_growing_one_lower_two
end P196.Direct196Nongrowth.Earlier000TenEightEightAncestorScalar
