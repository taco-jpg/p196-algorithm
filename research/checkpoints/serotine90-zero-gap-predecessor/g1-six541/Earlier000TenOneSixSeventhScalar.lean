import Std
/-! SOURCE_ONLY_UNCOMPILED. Original G5=6 terminal/matched continuation; physical and original23 attachments remain unfinished. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem six_terminal_next_cases
    (g e b d x y z : Nat)
    (hG : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = g % 10 + 6 + (g + x) / 10)
    (hBack : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    (g = 0 ∧ e = 6 ∧ b = 12 + y ∧ d = 5 + 2 * y + z) ∨
    ((g = 1 ∨ g = 10) ∧ e = 7 ∧ y = 0 ∧ z = 0 ∧ b = 14 ∧ d = 9) := by
  have hE9 : e ≤ 9 := by omega
  have hEM : e % 10 = e := Nat.mod_eq_of_lt (by omega)
  have hEYM : (e + y) % 10 = e + y := Nat.mod_eq_of_lt (by omega)
  have hBLinear : b = 2 * e + y := by
    rw [hEM, hEYM] at hB
    omega
  have hGMod := Nat.mod_add_div g 10
  have hBMod := Nat.mod_add_div (b + 1) 10
  have hBZMod := Nat.mod_add_div (b + z) 10
  omega

theorem six_matched_next_rows
    (u v r g x y z : Nat)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hG : g = 0 ∨ g = 1 ∨ g = 10)
    (hUBack : 0 = (u + x) / 10)
    (hVBack : 1 = (v + y) / 10)
    (hRBack : 0 = (r + z) / 10)
    (hUV : v = (u + 1) % 10 + (u + x) % 10)
    (hVR : r = v % 10 + (v + y) % 10)
    (hRG : g = r % 10 + (r + z) % 10) :
    ((g = 0 ∨ g = 1) ∧ u = 4 ∧ v = 10 ∧ r = 0 ∧
      x = 1 ∧ y = 0 ∧ z = g) ∨
    (g = 10 ∧ u = 5 ∧ v = 12 ∧ r = 5 ∧ x = 1 ∧ y = 1 ∧ z = 0) := by
  have hUM : (u + x) % 10 = u + x := Nat.mod_eq_of_lt (by omega)
  have hRM : r % 10 = r := Nat.mod_eq_of_lt (by omega)
  have hRZM : (r + z) % 10 = r + z := Nat.mod_eq_of_lt (by omega)
  rw [hUM] at hUV
  rw [hRM, hRZM] at hRG
  have hUMod := Nat.mod_add_div (u + 1) 10
  have hVMod := Nat.mod_add_div v 10
  have hVYMod := Nat.mod_add_div (v + y) 10
  omega

#print axioms six_terminal_next_cases
#print axioms six_matched_next_rows
end P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
