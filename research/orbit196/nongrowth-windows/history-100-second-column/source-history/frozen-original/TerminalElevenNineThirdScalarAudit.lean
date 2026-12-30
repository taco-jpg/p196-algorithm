import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
set_option autoImplicit false
set_option Elab.async false
#check (nine_bit : ∀ b : Nat, b ≤ 1 → (9 + b) / 10 = b)
#check (bit_cases : ∀ b : Nat, b ≤ 1 → b = 0 ∨ b = 1)
#check (solve_sum : ∀ x y z : Nat, x + y = z → x = z - y)
#check (growing_bad_values : ∀ x y a b : Nat, b ≤ 1 →
  a = (x + b) / 10 →
  y + 10 * ((x + 1) / 10 + a) = x + 10 + a →
  (x = 3 ∨ x = 8 ∨ x = 12 ∨ x = 17) →
  y = 3 ∨ y = 8 ∨ y = 13 ∨ y = 18)
#check (two_flat_bad_values : ∀ x y z b c : Nat,
  b ≤ 1 → c ≤ 1 → (x = 3 ∨ x = 8 ∨ x = 13 ∨ x = 18) →
  y + 10 * (x / 10 + (x + b) / 10) = 2 * x + b →
  z + 10 * (y / 10 + (y + c) / 10) = 2 * y + c → 12 ≤ z)
#print axioms nine_bit
#print axioms bit_cases
#print axioms solve_sum
#print axioms growing_bad_values
#print axioms two_flat_bad_values
