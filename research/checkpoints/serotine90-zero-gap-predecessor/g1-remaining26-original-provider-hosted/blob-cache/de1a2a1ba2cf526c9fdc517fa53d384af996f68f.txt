import P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

example
    (a b c g x y z : Nat)
    (hP : a ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  1 = (a + x) / 10 ∧
  0 = (b + y) / 10 ∧
  1 = (c + z) / 10 ∧
  b + 10 * (a / 10 + 1) = 2 * a + x ∧
  c + 10 * ((b + 1) / 10) = 2 * b + 1 + y ∧
  g + 10 * (c / 10 + 1) = 2 * c + z)
    (hMatch : (a = 13 ∧ g = 13) ∨
      (a = 14 ∧ (g = 14 ∨ g = 15 ∨ g = 16))) :
    (a ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
  1 = (a + x) / 10 ∧
  0 = (b + y) / 10 ∧
  1 = (c + z) / 10 ∧
  b + 10 * (a / 10 + 1) = 2 * a + x ∧
  c + 10 * ((b + 1) / 10) = 2 * b + 1 + y ∧
  g + 10 * (c / 10 + 1) = 2 * c + z) ∧
    ((a = 13 ∧ g = 13) ∨ (a = 14 ∧ (g = 14 ∨ g = 15 ∨ g = 16))) ∧
    ((a = 13 ∧ b = 7 ∧ c = 16 ∧ g = 13 ∧ x = 1 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 8 ∧ c = 17 ∧ g = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
    (a = 14 ∧ b = 8 ∧ c = 17 ∧ g = 15 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 14 ∧ b = 8 ∧ c = 18 ∧ g = 16 ∧ x = 0 ∧ y = 1 ∧ z = 0)) :=
  selected_high_fourth_ports a b c g x y z hP hMatch

#print axioms selected_high_fourth_ports
