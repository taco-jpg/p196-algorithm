import P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar

/-! SOURCE_ONLY_UNCOMPILED.
Scalar consequences of the SAME global G3=7 branch with temporary U5=7.
The terminal low bounds and the original Q->U growth map remain explicit.
No actual196 realization or P196 verdict is asserted here. -/
namespace P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar
open P196.Direct196Nongrowth.Earlier000SevenFourSixthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

theorem seven_sixth_seed_ports
    (b c g e x y z a t p : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ha : a ≤ 1) (ht : t ≤ 1)
    (hRBack : 0 = (c + z) / 10)
    (hGBack : a = (g + t) / 10)
    (hEBack : 0 = (e + p) / 10)
    (hUV : b = 7 % 10 + (7 + x) % 10)
    (hVR : c = b % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hGE : e = (g + 1) % 10 + (11 + a) % 10) :
    b = 14 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ e = 1 + a := by
  have h7x : (7 + x) % 10 = 7 + x := Nat.mod_eq_of_lt (by omega)
  simp only [Nat.reduceMod, h7x] at hUV
  have hBQ : b / 10 = 1 := by omega
  have hBYQ : (b + y) / 10 = 1 := by omega
  have hBM := Nat.mod_add_div b 10
  have hBYM := Nat.mod_add_div (b + y) 10
  rw [hBQ] at hBM
  rw [hBYQ] at hBYM
  have hX : x = 0 := by omega
  have hB : b = 14 := by omega
  have hY : y = 1 := by
    by_cases hY0 : y = 0
    · have hC8 : c = 8 := by omega
      have hCZ : (c + z) % 10 = c + z := Nat.mod_eq_of_lt (by omega)
      have hGHigh : g = 17 + z := by
        rw [hCZ, hC8] at hRG
        simp only [Nat.reduceAdd, Nat.reduceMod] at hRG
        omega
      have hA : a = 1 := by omega
      have hGQ : (g + 1) / 10 = 1 := by omega
      have hGM := Nat.mod_add_div (g + 1) 10
      rw [hGQ] at hGM
      rw [hA] at hGE
      simp only [Nat.reduceAdd, Nat.reduceMod] at hGE
      omega
    · omega
  have hC : c = 9 := by omega
  have hZ : z = 0 := by omega
  rw [hC, hZ] at hRG
  simp only [Nat.reduceAdd, Nat.reduceMod] at hRG
  have hG : g = 9 := hRG
  have hAQ : (11 + a) / 10 = 1 := by omega
  have hAM := Nat.mod_add_div (11 + a) 10
  rw [hAQ] at hAM
  have hE : e = 1 + a := by
    rw [hG] at hGE
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at hGE
    omega
  exact ⟨hB, hC, hG, hX, hY, hZ, hE⟩

theorem growing_seven_next_lower
    (a w x b u : Nat) (ha : a ≤ 18) (hx : x ≤ 1) (hb : b ≤ 1)
    (hBack : b = (a + x) / 10)
    (hInput : 7 = a % 10 + b % 10)
    (hNext : u = (w + a / 10) % 10 + (a + x) % 10) :
    (a = 7 ∨ a = 16) ∧ 6 ≤ u := by
  have hBMod : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  rw [hBMod] at hInput
  by_cases hSmall : a < 10
  · have hAMod : a % 10 = a := Nat.mod_eq_of_lt hSmall
    rw [hAMod] at hInput
    have hAUpper : a ≤ 7 := by omega
    have hQ : (a + x) / 10 = 0 := by omega
    have hB0 : b = 0 := hBack.trans hQ
    have hA : a = 7 := by omega
    have hSecond : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
    rw [hSecond] at hNext
    exact ⟨Or.inl hA, by omega⟩
  · have hQA : a / 10 = 1 := by omega
    have hQ : (a + x) / 10 = 1 := by omega
    have hB1 : b = 1 := hBack.trans hQ
    have hAM := Nat.mod_add_div a 10
    rw [hQA] at hAM
    have hA : a = 16 := by omega
    have hSecond := Nat.mod_add_div (a + x) 10
    rw [hQ] at hSecond
    exact ⟨Or.inr hA, by omega⟩

theorem terminal_reverse_one_next_low
    (e b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hEBack : 1 = (e + x) / 10)
    (hBBack : 0 = (b + y) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    10 ≤ e ∧ e ≤ 12 := by
  have hELower : 9 ≤ e := by omega
  have hENine : e ≠ 9 := by
    intro hNine
    have hHigh : d = 18 :=
      terminal_nine_pair_high e b d x y hx hy hNine hEBack hB hBBack hD
    omega
  have hETen : 10 ≤ e := by omega
  have hEQ : e / 10 = 1 := by omega
  have hEM := Nat.mod_add_div e 10
  have hEXM := Nat.mod_add_div (e + x) 10
  rw [hEQ] at hEM
  rw [← hEBack] at hEXM
  have hBM : b % 10 = b := Nat.mod_eq_of_lt (by omega)
  have hBYM : (b + y) % 10 = b + y := Nat.mod_eq_of_lt (by omega)
  rw [hBM, hBYM] at hD
  exact ⟨hETen, by omega⟩

theorem seven_next_middle_ports
    (a b c g e x y z : Nat)
    (hLower : 6 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUBack : 0 = (a + x) / 10)
    (hVBack : 1 = (b + y) / 10)
    (hRBack : 0 = (c + z) / 10)
    (hUV : b = a % 10 + (a + x) % 10)
    (hVR : c = (b + 1) % 10 + (b + y) % 10)
    (hRG : g = (c + 1) % 10 + (c + z) % 10)
    (hGE : e = (g + 1) % 10 + 9)
    (hELower : 10 ≤ e) (hEUpper : e ≤ 12) :
    a = 6 ∧ b = 12 ∧ c = 5 ∧ x = 0 ∧ y = 0 ∧ (g = 11 ∨ g = 12) := by
  have hAM : a % 10 = a := Nat.mod_eq_of_lt (by omega)
  have hAXM : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
  rw [hAM, hAXM] at hUV
  have hBLower : 12 ≤ b := by omega
  have hBUpper : b ≤ 18 := by omega
  have hB1Q : (b + 1) / 10 = 1 := by omega
  have hB1M := Nat.mod_add_div (b + 1) 10
  have hBYM := Nat.mod_add_div (b + y) 10
  rw [hB1Q] at hB1M
  rw [← hVBack] at hBYM
  have hCLower : 5 ≤ c := by omega
  have hCUpper : c ≤ 9 := by omega
  have hCNine : c ≠ 9 := by
    intro hC9
    have hZ : z = 0 := by omega
    rw [hC9, hZ] at hRG
    simp only [Nat.reduceAdd, Nat.reduceMod] at hRG
    rw [hRG] at hGE
    simp only [Nat.reduceAdd, Nat.reduceMod, Nat.zero_add] at hGE
    omega
  have hC1M : (c + 1) % 10 = c + 1 := Nat.mod_eq_of_lt (by omega)
  have hCZM : (c + z) % 10 = c + z := Nat.mod_eq_of_lt (by omega)
  rw [hC1M, hCZM] at hRG
  have hGQ : (g + 1) / 10 = 1 := by omega
  have hGM := Nat.mod_add_div (g + 1) 10
  rw [hGQ] at hGM
  have hA : a = 6 := by omega
  have hB : b = 12 := by omega
  have hC : c = 5 := by omega
  have hX : x = 0 := by omega
  have hY : y = 0 := by omega
  have hG : g = 11 ∨ g = 12 := by omega
  exact ⟨hA, hB, hC, hX, hY, hG⟩

theorem seven_then_six_ports
    (a w x y : Nat) (hA : a = 7 ∨ a = 16) (hx : x ≤ 1)
    (hReverse : x = (w + y) / 10)
    (hNext : 6 = (w + a / 10) % 10 + (a + x) % 10) :
    a = 16 ∧ w = 9 ∧ x = 0 ∧ y = 0 := by
  have hA16 : a = 16 := by
    rcases hA with hA7 | hA16
    · have hAX : (a + x) % 10 = a + x := Nat.mod_eq_of_lt (by omega)
      rw [hAX] at hNext
      omega
    · exact hA16
  have hAXQ : (a + x) / 10 = 1 := by omega
  have hAXM := Nat.mod_add_div (a + x) 10
  rw [hAXQ] at hAXM
  have hX : x = 0 := by omega
  have hWUpper : w ≤ 9 := by omega
  have hWQ : (w + 1) / 10 ≤ 1 := by omega
  have hWM := Nat.mod_add_div (w + 1) 10
  rw [hA16] at hNext
  simp only [Nat.reduceDiv] at hNext
  have hW : w = 9 := by omega
  have hY : y = 0 := by omega
  exact ⟨hA16, hW, hX, hY⟩

theorem zero_reverse_high_double_impossible
    (a b x y : Nat) (hLower : 9 ≤ a)
    (hUBack : 0 = (a + x) / 10) (hVBack : 0 = (b + y) / 10)
    (hUV : b = a % 10 + (a + x) % 10) : False := by
  have hA : a = 9 := by omega
  have hX : x = 0 := by omega
  rw [hA, hX] at hUV
  simp only [Nat.reduceAdd, Nat.reduceMod] at hUV
  omega

#print axioms seven_sixth_seed_ports
#print axioms growing_seven_next_lower
#print axioms terminal_reverse_one_next_low
#print axioms seven_next_middle_ports
#print axioms seven_then_six_ports
#print axioms zero_reverse_high_double_impossible
end P196.Direct196Nongrowth.Earlier000SevenSevenSixthScalar
