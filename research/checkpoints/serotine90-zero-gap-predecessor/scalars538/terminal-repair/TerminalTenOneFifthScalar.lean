import Std

/-! SOURCE_ONLY_UNCOMPILED.
Terminal restrictions for the SAME G3=10,G4=1 branch.
The physical wrapper must derive all ordinary/reverse carry equations
and both final-column bounds from the original arithmetic. -/
namespace P196.Direct196Nongrowth.TerminalTenOneFifthScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem one_fourth_terminal_ports
    (b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 4 + x) (hD : d = 2 * b + y) (hLow : d ≤ 9) :
    x = 0 ∧ b = 4 ∧ d = 8 + y := by
  omega

def OneTerminalFifthCases (g e : Nat) : Prop :=
  (g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)

private theorem two_flat_low_six_values
    (e b d x y : Nat) (he1 : 1 ≤ e)
    (hx : x ≤ 1) (hy : y ≤ 1)
    (hBack : 0 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    e = 1 ∨ e = 2 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by
  have he9 : e ≤ 9 := by omega
  have heMod : e % 10 = e := Nat.mod_eq_of_lt (by omega)
  have heBackMod : (e + x) % 10 = e + x := Nat.mod_eq_of_lt (by omega)
  rw [heMod, heBackMod] at hB
  have hb : b = 2 * e + x := by omega
  have hb18 : b ≤ 18 := by omega
  have hm1 := Nat.mod_add_div b 10
  have hm2 := Nat.mod_add_div (b + y) 10
  by_cases hb9 : b ≤ 9
  · have hbQ : b / 10 = 0 := by omega
    by_cases hby9 : b + y ≤ 9
    · have hbyQ : (b + y) / 10 = 0 := by omega
      have hd : d = 4 * e + 2 * x + y := by omega
      omega
    · have hbEq : b = 9 := by omega
      have hyEq : y = 1 := by omega
      have heEq : e = 4 := by omega
      exact Or.inr (Or.inr (Or.inl heEq))
  · have hbQ : b / 10 = 1 := by omega
    have hbyQ : (b + y) / 10 = 1 := by omega
    have hd : d + 20 = 4 * e + 2 * x + y := by omega
    omega

theorem one_fifth_terminal_cases
    (g e b d z x y : Nat) (hg : g ≤ 18)
    (hz : z ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = g % 10 + 1 + (g + z) / 10)
    (hBack : 0 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    OneTerminalFifthCases g e := by
  have he1 : 1 ≤ e := by
    clear hg hz hx hy hBack hB hD hLow
    omega
  have hCases := two_flat_low_six_values e b d x y he1 hx hy hBack hB hD hLow
  unfold OneTerminalFifthCases
  have hm := Nat.mod_add_div g 10
  by_cases hg8 : g ≤ 8
  · have hq : g / 10 = 0 := by
      clear hCases hE hBack hB hD hLow hx hy he1
      omega
    have hqz : (g + z) / 10 = 0 := by
      clear hCases hE hBack hB hD hLow hx hy he1
      omega
    have hLinear : e = g + 1 := by
      clear hCases hBack hB hD hLow hx hy he1
      omega
    clear hE hBack hB hD hLow hm hq hqz hx hy hz hg he1
    rcases hCases with he | he | he | he | he | he
    · exact Or.inl ⟨by omega, he⟩
    · exact Or.inr (Or.inl ⟨by omega, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩)))))
  · by_cases hg9 : g = 9
    · have hImpossible : False := by
        clear hCases hB hD hLow hg hz hy he1 hm
        rw [hg9] at hE
        simp only [Nat.reduceMod] at hE
        omega
      exact hImpossible.elim
    · have hq : g / 10 = 1 := by
        clear hCases hE hBack hB hD hLow hx hy he1
        omega
      have hqz : (g + z) / 10 = 1 := by
        clear hCases hE hBack hB hD hLow hx hy he1
        omega
      have hLinear : e + 8 = g := by
        clear hCases hBack hB hD hLow hx hy he1
        omega
      clear hE hBack hB hD hLow hm hq hqz hx hy hz hg he1
      rcases hCases with he | he | he | he | he | he
      · exfalso
        omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, he⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, he⟩))))))))))

def OneMatchedFifthCases (u v r g x y z : Nat) : Prop :=
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 1 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
  (u = 9 ∧ v = 0 ∧ r = 1 ∧ g = 3 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 4 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 5 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 3 ∧ g = 6 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 10 ∧ v = 2 ∧ r = 5 ∧ g = 10 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 12 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 1)

theorem one_fifth_matched_cases
    (u v r g e x y z : Nat)
    (hu9 : 9 ≤ u) (hu11 : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUV : v + 20 = 2 * u + 1 + x)
    (hVR : r = 2 * v + y) (hRG : g = 2 * r + z)
    (hTerminal : OneTerminalFifthCases g e) :
    OneMatchedFifthCases u v r g x y z := by
  have _ : 9 ≤ u := hu9
  have _ : u ≤ 11 := hu11
  unfold OneMatchedFifthCases
  rcases hTerminal with ⟨hg, _he⟩ | ⟨hg, _he⟩ | ⟨hg, _he⟩ |
    ⟨hg, _he⟩ | ⟨hg, _he⟩ | ⟨hg, _he⟩ | ⟨hg, _he⟩ |
    ⟨hg, _he⟩ | ⟨hg, _he⟩ | ⟨hg, _he⟩ | ⟨hg, _he⟩
  · refine Or.inl ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inl ?_)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inl ?_))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (?_))))))))))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

#print axioms one_fourth_terminal_ports
#print axioms one_fifth_terminal_cases
#print axioms one_fifth_matched_cases
end P196.Direct196Nongrowth.TerminalTenOneFifthScalar
