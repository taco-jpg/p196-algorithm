import P196.Direct196Nongrowth.Earlier000FourthOutputNine
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000FourthOutputNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

example
    (a b c x y z : Nat)
    (hP : FourthNineProfiles a b c 9 x y z) :
    FourthNineProfiles a b c 9 x y z ∧ (    (a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)) := by
  exact fourth_output_nine_profiles a b c x y z hP

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 4 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9)
    (hu2 : u 2 = 4)
    (hG2 : nextColumns (nextColumns (nextColumns u L) L) L 2 = 9) :
    (ThirdColumnContract u L ∧
    FourthNineResult u L (nextColumns (nextColumns (nextColumns u L) L) L 3)) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     g 3 = 9 →
       (fun (a b c x y z : Nat) =>
    (a = 9 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1) ∨
    (a = 12 ∧ b = 4 ∧ c = 9 ∧ x = 0 ∧ y = 0 ∧ z = 1) ∨
    (a = 13 ∧ b = 6 ∧ c = 14 ∧ x = 0 ∧ y = 1 ∧ z = 1) ∨
    (a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 1 ∧ y = 0 ∧ z = 1)) (u 3) (v 3) (r 3)
         (carry u (L - 4)) (carry v (L - 4)) (carry r (L - 4))) := by
  exact physical000_fourth_output_nine_profiles
    u L hu hL hu0 hcU hcV hcR hG hG1 hu2 hG2

#print axioms P196.Direct196Nongrowth.Earlier000FourthOutputNine.fourth_output_nine_profiles
#print axioms P196.Direct196Nongrowth.Earlier000FourthOutputNine.physical000_fourth_output_nine_profiles
