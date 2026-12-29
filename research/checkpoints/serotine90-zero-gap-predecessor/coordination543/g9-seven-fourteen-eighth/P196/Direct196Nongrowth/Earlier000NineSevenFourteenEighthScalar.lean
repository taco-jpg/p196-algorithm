import Std

/-! SOURCE_ONLY_UNCOMPILED research checkpoint.
Conditional scalar continuation of the SAME S7=14 arm.
No physical/actual attachment or branch exclusion is claimed. -/
namespace P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

def SevenFourteenEighthRows (s q u k e : Nat) : Prop :=
  (s = 13 ∧ q = 8 ∧ u = 9 ∧ k = 0 ∧ e = 1) ∨
  (s = 18 ∧ q = 17 ∧ u = 9 ∧ k = 1 ∧ e = 0) ∨
  (s = 18 ∧ q = 18 ∧ u = 10 ∧ k = 1 ∧ e = 1)

theorem fourteen_eighth_rows
    (s q u k e t : Nat)
    (hs : s ≤ 18) (hq : q ≤ 18)
    (hk : k ≤ 1) (he : e ≤ 1) (ht : t ≤ 1)
    (hu : 9 ≤ u)
    (hSReverse : 1 = (s + e) / 10)
    (hQReverse : k = (q + t) / 10)
    (hSQ : q = (s + 1) % 10 + (s + e) % 10)
    (hQU : u = (q + 1) % 10 + (10 + k) % 10) :
    SevenFourteenEighthRows s q u k e := by
  have hDelay : (10 + k) % 10 = k := by omega
  rw [hDelay] at hQU
  have hQCases :
      (q = 8 ∧ u = 9 ∧ k = 0) ∨
      (q = 17 ∧ u = 9 ∧ k = 1) ∨
      (q = 18 ∧ u = 10 ∧ k = 1) := by
    by_cases hK0 : k = 0
    · have hQ9 : q ≤ 9 := by omega
      have hNotNine : q ≠ 9 := by
        intro hNine
        have hU0 : u = 0 := by
          simpa only [hNine, hK0, Nat.reduceAdd, Nat.reduceMod] using hQU
        omega
      have hQ8 : q ≤ 8 := by omega
      have hMod : (q + 1) % 10 = q + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hMod, hK0, Nat.add_zero] at hQU
      exact Or.inl ⟨by omega, by omega, hK0⟩
    · have hK1 : k = 1 := by omega
      have hQ9 : 9 ≤ q := by omega
      have hNotNine : q ≠ 9 := by
        intro hNine
        have hU1 : u = 1 := by
          simpa only [hNine, hK1, Nat.reduceAdd, Nat.reduceMod] using hQU
        omega
      have hQ10 : 10 ≤ q := by omega
      have hDiv : (q + 1) / 10 = 1 := by omega
      have hMod := Nat.mod_add_div (q + 1) 10
      have hLinear : u + 8 = q := by omega
      by_cases hQ17 : q = 17
      · exact Or.inr (Or.inl ⟨hQ17, by omega, hK1⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, hK1⟩)
  have hQ8 : 8 ≤ q := by
    rcases hQCases with h8 | h17 | h18 <;> omega
  have hS9 : 9 ≤ s := by omega
  have hSNotNine : s ≠ 9 := by
    intro hNine
    have hE1 : e = 1 := by omega
    have hQ0 : q = 0 := by
      simpa only [hNine, hE1, Nat.reduceAdd, Nat.reduceMod] using hSQ
    omega
  have hS10 : 10 ≤ s := by omega
  have hDiv : (s + 1) / 10 = 1 := by omega
  have hMod1 := Nat.mod_add_div (s + 1) 10
  have hMod2 := Nat.mod_add_div (s + e) 10
  have hLinear : q + 20 = 2 * s + 1 + e := by omega
  unfold SevenFourteenEighthRows
  rcases hQCases with h8 | h17 | h18
  · exact Or.inl ⟨by omega, h8.1, h8.2.1, h8.2.2, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, h17.1, h17.2.1, h17.2.2, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, h18.1, h18.2.1, h18.2.2, by omega⟩)


/-- The maximal A=8 growing output fixes the opposite-carry nine seed. -/
theorem eight_emits_eighteen_nine_seed
    (a p z r : Nat) (ha : a ≤ 18) (hp : p ≤ 1)
    (hz : z ≤ 1) (hr : r ≤ 1)
    (hReverse : z = (a + r) / 10)
    (hEmit : 18 = (a + p) % 10 + (8 + 9 * p + z) % 10) :
    a = 9 ∧ p = 0 ∧ z = 1 ∧ r = 1 ∧ (a + p) / 10 = 0 := by
  have hLowBound : (a + p) % 10 ≤ 9 := by
    have h := Nat.mod_lt (a + p) (by decide : 0 < 10)
    omega
  have hP0 : p = 0 := by
    by_cases hZero : p = 0
    · exact hZero
    · have hOne : p = 1 := by omega
      have hDelay : (8 + 9 * p + z) % 10 = 7 + z := by
        rw [hOne]
        omega
      rw [hDelay] at hEmit
      omega
  have hDelay : (8 + 9 * p + z) % 10 = 8 + z := by
    rw [hP0]
    omega
  have hZ1 : z = 1 := by
    rw [hDelay] at hEmit
    omega
  have hEmitNine : 18 = a % 10 + 9 := by
    simpa only [hP0, hZ1, Nat.mul_zero, Nat.add_zero,
      Nat.reduceAdd, Nat.reduceMod] using hEmit
  have hMod : a % 10 = 9 := by omega
  have hA9 : a = 9 := by omega
  have hR1 : r = 1 := by omega
  refine ⟨hA9, hP0, hZ1, hR1, ?_⟩
  simp only [hA9, hP0, Nat.add_zero, Nat.reduceDiv]

#print axioms fourteen_eighth_rows
#print axioms eight_emits_eighteen_nine_seed
end P196.Direct196Nongrowth.Earlier000NineSevenFourteenEighthScalar
