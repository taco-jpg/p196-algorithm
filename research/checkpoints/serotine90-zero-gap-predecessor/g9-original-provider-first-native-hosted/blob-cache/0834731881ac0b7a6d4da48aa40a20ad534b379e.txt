import P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
open P196.Direct196Nongrowth.Earlier000OutputNineFourthPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c g x y z : Nat)
    (hP : ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z))) (hNine : g = 9) :
    ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)) ∧ ((a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)) := by
  exact output_nine_fourth_ports a b c g x y z hP hNine

#print axioms output_nine_fourth_ports
