import P196.Direct196Nongrowth.Earlier000FifteenFifth
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000FifteenFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (a b c d x y z : Nat) (hMin : 4 ≤ a)
    (hP : (fun (a b c d x y z : Nat) => x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
    0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
    b + 10 * ((a + 1) / 10) = 2 * a + 1 + x ∧
    c + 10 * (b / 10) = 2 * b + y ∧
    d + 10 * ((c + 1) / 10 + 1) = 2 * c + 1 + z) a b c d x y z) :
    (fun (a b c d x y z : Nat) => x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
    0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
    b + 10 * ((a + 1) / 10) = 2 * a + 1 + x ∧
    c + 10 * (b / 10) = 2 * b + y ∧
    d + 10 * ((c + 1) / 10 + 1) = 2 * c + 1 + z) a b c d x y z ∧
    (fun (a b c d x y z : Nat) => (a = 4 ∨ a = 9) ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    d = 17 + z ∧ (d = 17 ∨ d = 18)) a b c d x y z := by
  exact fifteen_fifth_profile a b c d x y z hMin hP

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFourth : FourthNineResult u L 15)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 15
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)))
    (hMin : 4 ≤ u 4) :
    FourthNineResult u L 15 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 15
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     (fun (a b c d x y z : Nat) => x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1 ∧
    0 = (a + x) / 10 ∧ 0 = (b + y) / 10 ∧ 1 = (c + z) / 10 ∧
    b + 10 * ((a + 1) / 10) = 2 * a + 1 + x ∧
    c + 10 * (b / 10) = 2 * b + y ∧
    d + 10 * ((c + 1) / 10 + 1) = 2 * c + 1 + z) (u 4) (v 4) (r 4) (g 4)
       (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5)) ∧
     (fun (a b c d x y z : Nat) => (a = 4 ∨ a = 9) ∧ b = 9 ∧ c = 18 ∧ x = 0 ∧ y = 0 ∧
    d = 17 + z ∧ (d = 17 ∨ d = 18)) (u 4) (v 4) (r 4) (g 4)
       (carry u (L - 5)) (carry v (L - 5)) (carry r (L - 5))) := by
  exact physical000_fifteen_fifth_profile u L hu hL hcU hcV hcR hFourth hPorts hMin

#print axioms P196.Direct196Nongrowth.Earlier000FifteenFifth.fifteen_fifth_profile
#print axioms P196.Direct196Nongrowth.Earlier000FifteenFifth.physical000_fifteen_fifth_profile
