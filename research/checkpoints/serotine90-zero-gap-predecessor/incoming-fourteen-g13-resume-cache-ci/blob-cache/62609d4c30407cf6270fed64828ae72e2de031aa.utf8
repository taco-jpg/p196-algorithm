import P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
open P196.Direct196Nongrowth.Earlier000TwelveFifthSixScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (s q u x y z : Nat)
    (hq : q ≤ 18) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hBackS : 0 = (s + x) / 10)
    (hBackQ : y = (q + z) / 10)
    (hSQ : q + 10 * ((s + 1) / 10) = 2 * s + 1 + x)
    (hQU : u = q % 10 + 4 + y)
    (hRange : u = 5 ∨ u = 6 ∨ u = 9) :
    ((u = 5 ∧ q = 1 ∧ s = 0 ∧ x = 0 ∧ y = 0) ∨
    (u = 5 ∧ q = 10 ∧ s = 4 ∧ x = 1 ∧ y = 1) ∨
    (u = 6 ∧ q = 2 ∧ s = 0 ∧ x = 1 ∧ y = 0) ∨
    (u = 6 ∧ q = 11 ∧ s = 5 ∧ x = 0 ∧ y = 1) ∨
    (u = 9 ∧ q = 5 ∧ s = 2 ∧ x = 0 ∧ y = 0) ∨
    (u = 9 ∧ q = 14 ∧ s = 6 ∧ x = 1 ∧ y = 1)) ∧ s ≤ 6 := by
  exact twelve_fifth_six_profiles s q u x y z hq hx hy hz hBackS hBackQ hSQ hQU hRange

#print axioms twelve_fifth_six_profiles
