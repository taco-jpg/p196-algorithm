import P196.Direct196Nongrowth.TerminalTenOneFifthScalar

open P196.Direct196Nongrowth.TerminalTenOneFifthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (b d x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hB : b = 4 + x) (hD : d = 2 * b + y) (hLow : d ≤ 9) :
    x = 0 ∧ b = 4 ∧ d = 8 + y := by
  exact one_fourth_terminal_ports b d x y hx hy hB hD hLow

example
    (g e b d z x y : Nat) (hg : g ≤ 18)
    (hz : z ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = g % 10 + 1 + (g + z) / 10)
    (hBack : 0 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    OneTerminalFifthCases g e := by
  exact one_fifth_terminal_cases g e b d z x y hg hz hx hy hE hBack hB hD hLow

example
    (u v r g e x y z : Nat)
    (hu9 : 9 ≤ u) (hu11 : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUV : v + 20 = 2 * u + 1 + x)
    (hVR : r = 2 * v + y) (hRG : g = 2 * r + z)
    (hTerminal : OneTerminalFifthCases g e) :
    OneMatchedFifthCases u v r g x y z := by
  exact one_fifth_matched_cases u v r g e x y z hu9 hu11 hx hy hz hUV hVR hRG hTerminal

example
    (g e b d z x y : Nat) (hg : g ≤ 18)
    (hz : z ≤ 1) (hx : x ≤ 1) (hy : y ≤ 1)
    (hE : e = g % 10 + 1 + (g + z) / 10)
    (hBack : 0 = (e + x) / 10)
    (hB : b = e % 10 + (e + x) % 10)
    (hD : d = b % 10 + (b + y) % 10)
    (hLow : d ≤ 9) :
    ((g = 0 ∧ e = 1) ∨ (g = 1 ∧ e = 2) ∨
  (g = 3 ∧ e = 4) ∨ (g = 4 ∧ e = 5) ∨
  (g = 5 ∧ e = 6) ∨ (g = 6 ∧ e = 7) ∨
  (g = 10 ∧ e = 2) ∨ (g = 12 ∧ e = 4) ∨
  (g = 13 ∧ e = 5) ∨ (g = 14 ∧ e = 6) ∨
  (g = 15 ∧ e = 7)) := by
  exact one_fifth_terminal_cases g e b d z x y hg hz hx hy hE hBack hB hD hLow

example
    (u v r g e x y z : Nat)
    (hu9 : 9 ≤ u) (hu11 : u ≤ 11)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hUV : v + 20 = 2 * u + 1 + x)
    (hVR : r = 2 * v + y) (hRG : g = 2 * r + z)
    (hTerminal : OneTerminalFifthCases g e) :
    ((u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 0 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
  (u = 9 ∧ v = 0 ∧ r = 0 ∧ g = 1 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
  (u = 9 ∧ v = 0 ∧ r = 1 ∧ g = 3 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 4 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 10 ∧ v = 1 ∧ r = 2 ∧ g = 5 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 10 ∧ v = 1 ∧ r = 3 ∧ g = 6 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 10 ∧ v = 2 ∧ r = 5 ∧ g = 10 ∧ x = 1 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 12 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 14 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
  (u = 11 ∧ v = 3 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 1)) := by
  exact one_fifth_matched_cases u v r g e x y z hu9 hu11 hx hy hz hUV hVR hRG hTerminal

#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthScalar.one_fourth_terminal_ports
#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthScalar.one_fifth_terminal_cases
#print axioms P196.Direct196Nongrowth.TerminalTenOneFifthScalar.one_fifth_matched_cases
