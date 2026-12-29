import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
Scalar steps for the genuine-global G3=7 branch with the temporary case U5=4.
All bits are supplied carries of the SAME physical rows.
These lemmas do not assert a P196 exclusion or an actual realization. -/
namespace P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

theorem four_sixth_seed_ports
    (b c d x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hVBack : 1 = (b + y) / 10) (hRBack : 0 = (c + z) / 10)
    (hUV : b = 4 % 10 + (4 + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : d = (c + 1) % 10 + (c + z) % 10) :
    b = 9 ∧ c = 9 ∧ d = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  have h4x : (4 + x) % 10 = 4 + x := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.reduceMod, h4x] at hUV
  have hB : b = 9 := by omega
  have hX : x = 1 := by omega
  have hY : y = 1 := by omega
  rw [hB, hY] at hVR
  simp only [Nat.reduceAdd, Nat.reduceMod] at hVR
  have hC : c = 9 := hVR
  have hZ : z = 0 := by omega
  rw [hC, hZ] at hRG
  simp only [Nat.reduceAdd, Nat.reduceMod] at hRG
  exact ⟨hB, hC, hRG, hX, hY, hZ⟩

theorem growing_four_next_upper
    (a w x b u : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hb : b ≤ 1)
    (hBack : b = (a + x) / 10)
    (hInput : 4 = a % 10 + b % 10)
    (hNext : u = (w + a / 10) % 10 + (a + x) % 10) :
    (a = 4 ∨ a = 13) ∧ u ≤ 14 := by
  have hBMod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  rw [hBMod] at hInput
  have hFirst : (w + a / 10) % 10 ≤ 9 := by
    have := Nat.mod_lt (w + a / 10) (by decide : 0 < 10)
    omega
  by_cases hSmall : a < 10
  · have hAMod : a % 10 = a := Nat.mod_eq_of_lt hSmall
    rw [hAMod] at hInput
    have hA4 : a ≤ 4 := by omega
    have hQ : (a + x) / 10 = 0 := by omega
    have hB0 : b = 0 := hBack.trans hQ
    have hA : a = 4 := by omega
    have hSecond : (a + x) % 10 ≤ 5 := by
      have hM : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
      rw [hM]
      omega
    exact ⟨Or.inl hA, by omega⟩
  · have hQA : a / 10 = 1 := by omega
    have hQ : (a + x) / 10 = 1 := by omega
    have hB1 : b = 1 := hBack.trans hQ
    have hAMod := Nat.mod_add_div a 10
    rw [hQA] at hAMod
    have hA : a = 13 := by omega
    have hSecond : (a + x) % 10 ≤ 4 := by
      have hM := Nat.mod_add_div (a + x) 10
      rw [hQ] at hM
      omega
    exact ⟨Or.inr hA, by omega⟩

theorem terminal_nine_seed_low
    (a x y e b d : Nat) (ha : a ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 1 + a)
    (hB : b = (e + 1) % 10 + (e + x) % 10)
    (hD : d = (b + 1) % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    a = 0 ∧ e = 1 ∧ b = 3 + x ∧ 2 * x + y ≤ 2 := by
  have hE1 : (e + 1) % 10 = e + 1 := Nat.mod_eq_of_lt (by omega)
  have hEX : (e + x) % 10 = e + x := Nat.mod_eq_of_lt (by omega)
  rw [hE1, hEX] at hB
  have hBUpper : b ≤ 6 := by omega
  have hB1 : (b + 1) % 10 = b + 1 := Nat.mod_eq_of_lt (by omega)
  have hBY : (b + y) % 10 = b + y := Nat.mod_eq_of_lt (by omega)
  rw [hB1, hBY] at hD
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem bounded_next_triple_nine
    (a b c d x y z : Nat) (ha : a ≤ 14)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUBack : 1 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : d = (c + 1) % 10 + (c + z) % 10) :
    b = 9 ∧ c = 9 ∧ d = 9 := by
  have hALower : 9 ≤ a := by omega
  have hBUpper : b ≤ 9 := by
    by_cases hA9 : a = 9
    · have hX : x = 1 := by omega
      have hEmit := hUV
      rw [hA9, hX] at hEmit
      simp only [Nat.reduceAdd, Nat.reduceMod] at hEmit
      omega
    · have hQA : a / 10 = 1 := by omega
      have hM := Nat.mod_add_div a 10
      have hMX := Nat.mod_add_div (a + x) 10
      rw [hQA] at hM
      rw [← hUBack] at hMX
      omega
  have hB9 : b = 9 := by omega
  have hY : y = 1 := by omega
  rw [hB9, hY] at hVR
  simp only [Nat.reduceAdd, Nat.reduceMod] at hVR
  have hC9 : c = 9 := hVR
  have hZ : z = 0 := by omega
  rw [hC9, hZ] at hRG
  simp only [Nat.reduceAdd, Nat.reduceMod] at hRG
  exact ⟨hB9, hC9, hRG⟩

theorem terminal_nine_pair_high
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = 9) (hEBack : 1 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hBBack : 0 = (b + y) / 10)
    (hD : d = b % 10 + (b + y) % 10) : d = 18 := by
  have hX : x = 1 := by omega
  rw [hE, hX] at hB
  simp only [Nat.reduceAdd, Nat.reduceMod] at hB
  have hB9 : b = 9 := hB
  have hY : y = 0 := by omega
  rw [hB9, hY] at hD
  simpa only [Nat.reduceAdd, Nat.reduceMod] using hD

#print axioms four_sixth_seed_ports
#print axioms growing_four_next_upper
#print axioms terminal_nine_seed_low
#print axioms bounded_next_triple_nine
#print axioms terminal_nine_pair_high
end P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
