import P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
open P196.Direct196Nongrowth.Earlier000TenOneSixSeventhScalar
set_option autoImplicit false
set_option Elab.async false

example
    (g e b d x y z : Nat)
    (hG : g ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hE : e = g % 10 + 6 + (g + x) / 10)
    (hBack : 0 = (e + y) / 10)
    (hB : b = e % 10 + (e + y) % 10)
    (hD : d = (b + 1) % 10 + (b + z) % 10)
    (hLow : d ≤ 9) :
    (g = 0 ∧ e = 6 ∧ b = 12 + y ∧ d = 5 + 2 * y + z) ∨
    ((g = 1 ∨ g = 10) ∧ e = 7 ∧ y = 0 ∧ z = 0 ∧ b = 14 ∧ d = 9) := by
  exact six_terminal_next_cases g e b d x y z hG hx hy hz hE hBack hB hD hLow

example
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
  exact six_matched_next_rows u v r g x y z hx hy hz hG hUBack hVBack hRBack hUV hVR hRG

#print axioms six_terminal_next_cases
#print axioms six_matched_next_rows
