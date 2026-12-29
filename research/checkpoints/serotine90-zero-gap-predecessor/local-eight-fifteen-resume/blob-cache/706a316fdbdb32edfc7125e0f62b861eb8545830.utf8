import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Six exact matched fifth profiles through an S12 -> Q4 -> U14 history.
The equations bind the SAME inward carries; no tuple enumeration. -/
namespace P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

def TwelveFifthProfiles (s q u x y : Nat) : Prop :=
    (u = 5 ∧ q = 1 ∧ s = 0 ∧ x = 0 ∧ y = 0) ∨
    (u = 5 ∧ q = 10 ∧ s = 4 ∧ x = 1 ∧ y = 1) ∨
    (u = 6 ∧ q = 2 ∧ s = 0 ∧ x = 1 ∧ y = 0) ∨
    (u = 6 ∧ q = 11 ∧ s = 5 ∧ x = 0 ∧ y = 1) ∨
    (u = 9 ∧ q = 5 ∧ s = 2 ∧ x = 0 ∧ y = 0) ∨
    (u = 9 ∧ q = 14 ∧ s = 6 ∧ x = 1 ∧ y = 1)

private theorem twelve_fifth_six_core
    (s q u x y z : Nat)
    (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBackS : 0 = (s + x) / 10)
    (hBackQ : y = (q + z) / 10)
    (hSQ : q + 10 * ((s + 1) / 10) = 2 * s + 1 + x)
    (hQU : u = q % 10 + 4 + y)
    (hRange : u = 5 ∨ u = 6 ∨ u = 9) :
    TwelveFifthProfiles s q u x y ∧ s ≤ 6 := by
  have hUUpper : u ≤ 9 := by
    rcases hRange with h5 | h6 | h9 <;> omega
  have hQNotNine : q ≠ 9 := by
    intro h9
    rw [h9] at hQU
    simp only [Nat.reduceMod] at hQU
    omega
  have hsUpper : s ≤ 9 := by omega
  have hsNotNine : s ≠ 9 := by
    intro hs9
    have hx0 : x = 0 := by omega
    have h := hSQ
    rw [hs9, hx0] at h
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at h
    exact hQNotNine (by omega)
  have hSQuot : (s + 1) / 10 = 0 := by omega
  have hLinear : q = 2 * s + 1 + x := by
    have h := hSQ
    rw [hSQuot] at h
    omega
  by_cases hy0 : y = 0
  · have hqSmall : q < 10 := by omega
    have hMod : q % 10 = q := Nat.mod_eq_of_lt hqSmall
    have hU : u = q + 4 := by
      simpa only [hMod, hy0, Nat.add_zero] using hQU
    have hBound : s ≤ 6 := by omega
    refine ⟨?_, hBound⟩
    rcases hRange with h5 | h6 | h9
    · exact Or.inl ⟨h5, by omega, by omega, by omega, hy0⟩
    · exact Or.inr (Or.inr (Or.inl
        ⟨h6, by omega, by omega, by omega, hy0⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h9, by omega, by omega, by omega, hy0⟩))))
  · have hy1 : y = 1 := by omega
    have hqLower : 10 ≤ q := by omega
    have hMod : q % 10 = q - 10 := by omega
    have hU : u + 5 = q := by omega
    have hBound : s ≤ 6 := by omega
    refine ⟨?_, hBound⟩
    rcases hRange with h5 | h6 | h9
    · exact Or.inr (Or.inl
        ⟨h5, by omega, by omega, by omega, hy1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h6, by omega, by omega, by omega, hy1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨h9, by omega, by omega, by omega, hy1⟩))))

theorem twelve_fifth_six_profiles
    (s q u x y z : Nat)
    (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBackS : 0 = (s + x) / 10)
    (hBackQ : y = (q + z) / 10)
    (hSQ : q + 10 * ((s + 1) / 10) = 2 * s + 1 + x)
    (hQU : u = q % 10 + 4 + y)
    (hRange : u = 5 ∨ u = 6 ∨ u = 9) :
    TwelveFifthProfiles s q u x y ∧ s ≤ 6 := by
  exact twelve_fifth_six_core s q u x y z hq hx hy hz hBackS hBackQ hSQ hQU hRange

#print axioms twelve_fifth_six_profiles
end P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
