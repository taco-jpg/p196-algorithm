import Std

/-! SOURCE_ONLY_UNCOMPILED.
Narrow arithmetic for the original G9/U6=7/Q6=3/S6=11 continuation.
The physical attachment must supply the SAME rows and active indices. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem zero_reverse_lower_three
    (a b c x y z : Nat) (hx : x ≤ 1) (_hy : y ≤ 1) (_hz : z ≤ 1)
    (hA3 : 3 ≤ a)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 0 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10) :
    a = 4 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 0 := by
  have hAX : a + x < 10 := by omega
  have hA : a < 10 := by omega
  have hBY : b + y < 10 := by omega
  have hCZ : c + z < 10 := by omega
  rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hAX] at hAB
  have hABLinear : b = 2 * a + x := by omega
  have hB6 : 6 ≤ b := by omega
  have hB9 : b = 9 := by
    by_cases hB8 : b ≤ 8
    · have hBOne : b + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt hBOne, Nat.mod_eq_of_lt hBY] at hBC
      omega
    · omega
  have hY : y = 0 := by omega
  have hC9 : c = 9 := by
    simpa only [hB9, hY, Nat.reduceAdd, Nat.reduceMod] using hBC
  exact ⟨by omega, hB9, hC9, by omega, hY, by omega⟩

theorem eleven_flat_four_source
    (s q z e : Nat) (hS1 : 1 ≤ s) (hz : z ≤ 1) (he : e ≤ 1)
    (hBack : 0 = (s + e) / 10)
    (hQ : q = 1 + 9 * z)
    (hEmit : q = (s + 1) % 10 + (s + e) % 10) :
    s = 4 ∧ q = 10 ∧ z = 1 ∧ e = 1 := by
  have hS9 : s ≤ 9 := by omega
  have hNoNine : s ≠ 9 := by
    intro hNine
    have hE0 : e = 0 := by omega
    have hQ9 : q = 9 := by
      simpa only [hNine, hE0, Nat.reduceAdd, Nat.reduceMod] using hEmit
    omega
  have hSOne : s + 1 < 10 := by omega
  have hSE : s + e < 10 := by omega
  rw [Nat.mod_eq_of_lt hSOne, Nat.mod_eq_of_lt hSE] at hEmit
  omega

theorem small_high_flat_to_ten_growing_impossible
    (s q u x y : Nat) (hS12 : s ≤ 12) (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 1 = (s + x) / 10)
    (hSQ : q = s % 10 + (s + x) % 10)
    (hQU : u = (q + 1) % 10 + (10 + y) % 10)
    (hU9 : 9 ≤ u) : False := by
  have hS9 : 9 ≤ s := by omega
  have hTenY : (10 + y) % 10 = y := by omega
  rw [hTenY] at hQU
  by_cases hNine : s = 9
  · have hX1 : x = 1 := by omega
    have hQ9 : q = 9 := by
      simpa only [hNine, hX1, Nat.reduceAdd, Nat.reduceMod] using hSQ
    rw [hQ9] at hQU
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at hQU
    omega
  · have hS10 : 10 ≤ s := by omega
    have hSQ1 : s / 10 = 1 := by omega
    have hm0 := Nat.mod_add_div s 10
    have hm1 := Nat.mod_add_div (s + x) 10
    have hQ5 : q ≤ 5 := by omega
    have hQOne : q + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hQOne] at hQU
    omega

#print axioms zero_reverse_lower_three
#print axioms eleven_flat_four_source
#print axioms small_high_flat_to_ten_growing_impossible
end P196.Direct196Nongrowth.Earlier000NineSevenElevenEighthScalar
