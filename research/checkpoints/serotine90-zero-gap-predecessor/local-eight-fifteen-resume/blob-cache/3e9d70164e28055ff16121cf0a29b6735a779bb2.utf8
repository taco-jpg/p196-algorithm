import P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (a b c g x y z : Nat)
    (hLower : 5 ≤ a) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    (a = 5 ∨ a = 6 ∨ a = 9) ∧
    2 ≤ c ∧ 5 ≤ g ∧ g ≤ 18 ∧
    (a = 5 → b = 11 + x ∧ c = 2 + 2 * x + y ∧
      g = 5 + 4 * x + 2 * y + z) ∧
    (a = 6 → b = 13 + x ∧ c = 6 + 2 * x + y) ∧
    (a = 9 → b = 9 ∧ c = 9 ∧ g = 9 ∧ x = 0 ∧ y = 1 ∧ z = 0) := by
  exact high_sixteen_fifth_profiles a b c g x y z
    hLower hx hy hz hA hB hC hAB hBC hCG

#print axioms high_sixteen_fifth_profiles
