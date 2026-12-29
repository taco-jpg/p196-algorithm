import P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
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

example (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hLowU : carry u 5 = 1)
    (hLowV : carry (nextColumns u L) 5 = 0)
    (hLowR : carry (nextColumns (nextColumns u L) L) 5 = 1)
    (hBackR : carry (nextColumns (nextColumns u L) L) (L-5) = 0)
    (hRange : u 5 = 6 ∨ u 5 = 7) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    ((carry u (L-6)) ≤ 1 ∧ (carry v (L-6)) ≤ 1 ∧ (carry r (L-6)) ≤ 1 ∧ ((u 5) = 6 ∨ (u 5) = 7) ∧
  0 = ((r 5)+(carry r (L-6)))/10 ∧
  (v 5) = ((u 5)+1)%10 + ((u 5)+(carry u (L-6)))%10 ∧
  (r 5) = (v 5)%10 + ((v 5)+(carry v (L-6)))%10 ∧
  (g 5) = ((r 5)+1)%10 + ((r 5)+(carry r (L-6)))%10) ∧
    ((u 5) = 6 ∧
  (((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 13 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 6 ∧ (g 5) = 14 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 15 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 13 ∧ (r 5) = 7 ∧ (g 5) = 16 ∧ (carry u (L-6)) = 0 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 17 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 0) ∨
   ((v 5) = 14 ∧ (r 5) = 8 ∧ (g 5) = 18 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 0 ∧ (carry r (L-6)) = 1) ∨
   ((v 5) = 14 ∧ (r 5) = 9 ∧ (g 5) = 9 ∧ (carry u (L-6)) = 1 ∧ (carry v (L-6)) = 1 ∧ (carry r (L-6)) = 0))) ∧
    carry u 6 = 0 ∧ carry v 6 = 1 ∧
    carry u (L-5) = 0 ∧ carry v (L-5) = 1 := by
  exact physical_high_sixteen_sixth_residual u L hu hL hcU hcV hcR hLowU hLowV hLowR hBackR hRange

#print axioms physical_high_sixteen_sixth_residual
