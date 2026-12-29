import Std

/-! SOURCE_ONLY_UNCOMPILED.
The SAME older growing B->S edge at S4=12,S5=12 forces S6>=8.
Together with Q5=5, flat S->Q, growing Q->U and reverseU6=0,
this rules out the U5=11 arm of the matched G4=1 terminal branch.
Physical/original23 attachment must supply these exact premises. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem twelve_from_three_or_twelve
    (p b z t : Nat) (hp : p ≤ 1) (hb : b ≤ 18) (hz : z ≤ 1)
    (hOutput : 12 = (b + p) % 10 + (3 + 9 * p + (b + z) / 10) % 10)
    (hLower : (b + z) % 10 ≤ t) :
    ((b = 9 ∧ p = 0 ∧ z = 0) ∨ b = 18) ∧ 8 ≤ t := by
  have hqBound : (b + z) / 10 ≤ 1 := by omega
  have hqCases : (b + z) / 10 = 0 ∨ (b + z) / 10 = 1 := by omega
  have hm0 := Nat.mod_add_div b 10
  have hm1 := Nat.mod_add_div (b + 1) 10
  have hRemLt : (b + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
  have hCases : (b = 9 ∧ p = 0 ∧ z = 0) ∨ b = 18 := by
    have hpCases : p = 0 ∨ p = 1 := by omega
    rcases hpCases with rfl | rfl
    · simp only [Nat.mul_zero, Nat.add_zero] at hOutput
      rcases hqCases with hq0 | hq1
      · have hb9 : b ≤ 9 := by omega
        have hMod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
        rw [hq0, hMod] at hOutput
        simp only [Nat.add_zero, Nat.reduceMod] at hOutput
        exact Or.inl ⟨by omega, rfl, by omega⟩
      · rw [hq1] at hOutput
        simp only [Nat.reduceAdd, Nat.reduceMod] at hOutput
        have hb9 : 9 ≤ b := by omega
        exact Or.inr (by omega)
    · simp only [Nat.mul_one, Nat.reduceAdd] at hOutput
      rcases hqCases with hq0 | hq1
      · rw [hq0] at hOutput
        simp only [Nat.add_zero, Nat.reduceMod] at hOutput
        omega
      · rw [hq1] at hOutput
        simp only [Nat.reduceAdd, Nat.reduceMod] at hOutput
        have hb9 : 9 ≤ b := by omega
        exact Or.inr (by omega)
  refine ⟨hCases, ?_⟩
  rcases hCases with ⟨rfl, rfl, rfl⟩ | rfl
  · simp only [Nat.add_zero, Nat.reduceMod] at hLower
    omega
  · have hMod : (18 + z) % 10 = 8 + z := by omega
    rw [hMod] at hLower
    omega

theorem twelve_source_sixth_impossible
    (s q u x y : Nat) (hs8 : 8 ≤ s) (hu9 : u ≤ 9) (hx : x ≤ 1)
    (hSBack : 0 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQU : u = q % 10 + 5 + y) :
    False := by
  have hsCases : s = 8 ∨ s = 9 := by omega
  rcases hsCases with rfl | rfl
  · have hQ : q = 17 + x := by omega
    have hMod : q % 10 = 7 + x := by omega
    rw [hMod] at hQU
    omega
  · have hx0 : x = 0 := by omega
    have hQ : q = 9 := by
      simpa only [hx0, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hSQ
    rw [hQ] at hQU
    simp only [Nat.reduceMod] at hQU
    omega

#print axioms twelve_from_three_or_twelve
#print axioms twelve_source_sixth_impossible
end P196.Direct196Nongrowth.Earlier000TenOneTwelveOlderScalar
