import Std

/-! SOURCE_ONLY_UNCOMPILED.
Exact scalar obligations for the G3=10,G4=1 branch.
No global exclusion or native verification is claimed by this source freeze.
The final two lemmas preserve the SAME Q/S ancestor variables. -/
namespace P196.Direct196Nongrowth.Earlier000TenFourthOneScalars

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem ten_one_fifth_ports
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 1 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0 := by
  by_cases hC8 : c ≤ 8
  · have hQuot : (c + 1) / 10 = 0 := by omega
    rw [hQuot] at hCG
    simp only [Nat.mul_zero, Nat.add_zero] at hCG
    omega
  · have hC9 : c = 9 := by omega
    rw [hC9] at hCG
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hCG
    omega

theorem one_zero_zero_sixth_range
    (a b c g x y z : Nat) (ha : a ≤ 18)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    (a = 9 ∨ a = 10 ∨ a = 11) ∧
    b ≤ 4 ∧ c ≤ 9 ∧
    (a + 1) / 10 = 1 ∧ b / 10 = 0 ∧ c / 10 = 0 ∧
    b + 20 = 2 * a + 1 + x ∧ c = 2 * b + y ∧ g = 2 * c + z ∧
    g + 76 = 8 * a + 4 * x + 2 * y + z ∧ g ≤ 18 := by
  have ha9 : 9 ≤ a := by omega
  have hAQ : (a + 1) / 10 = 1 := by omega
  have hB9 : b ≤ 9 := by omega
  have hC9 : c ≤ 9 := by omega
  have hBM : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  have hBYM : (b + y) % 10 = b + y := Nat.mod_eq_of_lt (by omega)
  have hCM : c % 10 = c := Nat.mod_eq_of_lt (by omega)
  have hCZM : (c + z) % 10 = c + z := Nat.mod_eq_of_lt (by omega)
  have hBCBalance : c = 2 * b + y := by
    rw [hBM, hBYM] at hBC
    omega
  have hCGBalance : g = 2 * c + z := by
    rw [hCM, hCZM] at hCG
    omega
  have hABBalance : b + 20 = 2 * a + 1 + x := by
    have hm1 := Nat.mod_add_div (a + 1) 10
    have hm2 := Nat.mod_add_div (a + x) 10
    omega
  have hb4 : b ≤ 4 := by omega
  have ha11 : a ≤ 11 := by omega
  refine ⟨by omega, hb4, hC9, hAQ, by omega, by omega,
    hABBalance, hBCBalance, hCGBalance, ?_, ?_⟩
  · omega
  · omega

theorem high_seventeen_ancestor_impossible
    (a q s x y z : Nat)
    (ha9 : 9 ≤ a) (ha11 : a ≤ 11) (hs7 : 7 ≤ s)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hSBack : 0 = (s + z) / 10)
    (hSQ : q = (s + 1) % 10 + (s + z) % 10)
    (hQBack : x = (q + y) / 10)
    (hQU : a = (q + 1) % 10 + (15 + x) % 10) :
    False := by
  have hs9 : s ≤ 9 := by omega
  have hSZ : (s + z) % 10 = s + z := Nat.mod_eq_of_lt (by omega)
  by_cases hs8 : s ≤ 8
  · have hSOne : (s + 1) % 10 = s + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hSOne, hSZ] at hSQ
    have hq15 : 15 ≤ q := by omega
    have hq18 : q ≤ 18 := by omega
    have hx1 : x = 1 := by omega
    have hQMod : (q + 1) % 10 = q - 9 := by omega
    rw [hQMod, hx1] at hQU
    simp only [Nat.reduceAdd, Nat.reduceMod] at hQU
    omega
  · have hs : s = 9 := by omega
    have hz0 : z = 0 := by omega
    have hq9 : q = 9 := by
      simpa only [hs, hz0, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] using hSQ
    rw [hq9] at hQU
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at hQU
    have hSmall : (15 + x) % 10 = 5 + x := by omega
    rw [hSmall] at hQU
    omega

theorem low_twelve_ancestor_sixth_cases
    (a q s y z : Nat)
    (ha9 : 9 ≤ a) (ha11 : a ≤ 11) (hs18 : s ≤ 18)
    (hy : y ≤ 1) (hz : z ≤ 1)
    (hSBack : 1 = (s + z) / 10)
    (hSQ : q = (s + 1) % 10 + (s + z) % 10)
    (hQBack : 0 = (q + y) / 10)
    (hQU : a = q % 10 + 6) :
    (a = 9 ∧ q = 3 ∧ s = 11 ∧ z = 0) ∨
    (a = 10 ∧ q = 4 ∧ s = 11 ∧ z = 1) ∨
    (a = 11 ∧ q = 5 ∧ s = 12 ∧ z = 0) := by
  have hq9 : q ≤ 9 := by omega
  have hQM : q % 10 = q := Nat.mod_eq_of_lt (by omega)
  rw [hQM] at hQU
  have hs9 : 9 ≤ s := by omega
  have hSQDiv : (s + 1) / 10 = 1 := by omega
  have hBalance : q + 20 = 2 * s + 1 + z := by
    have hm1 := Nat.mod_add_div (s + 1) 10
    have hm2 := Nat.mod_add_div (s + z) 10
    omega
  have hCases : a = 9 ∨ a = 10 ∨ a = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · exact Or.inl ⟨h9, by omega, by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨h10, by omega, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨h11, by omega, by omega, by omega⟩)

#print axioms ten_one_fifth_ports
#print axioms one_zero_zero_sixth_range
#print axioms high_seventeen_ancestor_impossible
#print axioms low_twelve_ancestor_sixth_cases
end P196.Direct196Nongrowth.Earlier000TenFourthOneScalars
