import P196.Direct196Nongrowth.Earlier000HighSixteenSixthScalar
open P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (u v r g x y z : Nat)
    (hE : (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ (u = 6 ∨ u = 7) ∧
  0 = (r+z)/10 ∧
  v = (u+1)%10 + (u+x)%10 ∧
  r = v%10 + (v+y)%10 ∧
  g = (r+1)%10 + (r+z)%10)) :
    (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧ (u = 6 ∨ u = 7) ∧
  0 = (r+z)/10 ∧
  v = (u+1)%10 + (u+x)%10 ∧
  r = v%10 + (v+y)%10 ∧
  g = (r+1)%10 + (r+z)%10) ∧
    (u = 6 ∧
  ((v = 13 ∧ r = 6 ∧ g = 13 ∧ x = 0 ∧ y = 0 ∧ z = 0) ∨
   (v = 13 ∧ r = 6 ∧ g = 14 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
   (v = 13 ∧ r = 7 ∧ g = 15 ∧ x = 0 ∧ y = 1 ∧ z = 0) ∨
   (v = 13 ∧ r = 7 ∧ g = 16 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
   (v = 14 ∧ r = 8 ∧ g = 17 ∧ x = 1 ∧ y = 0 ∧ z = 0) ∨
   (v = 14 ∧ r = 8 ∧ g = 18 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
   (v = 14 ∧ r = 9 ∧ g = 9 ∧ x = 1 ∧ y = 1 ∧ z = 0))) := by
  exact high_sixteen_sixth_profiles u v r g x y z hE

#print axioms high_sixteen_sixth_profiles

