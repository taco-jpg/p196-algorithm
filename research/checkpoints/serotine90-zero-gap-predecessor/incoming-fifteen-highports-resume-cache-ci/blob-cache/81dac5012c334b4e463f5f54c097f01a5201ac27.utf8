import P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000HighSixteenFifthPhysical
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hFull : FourthNineResult u L 16)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 16
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)))
    (hLower : 5 ≤ u 4) :
    FourthNineResult u L 16 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 16
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    5 ≤ u 4 ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     (((u 4) = 5 ∨ (u 4) = 6 ∨ (u 4) = 9) ∧
    2 ≤ (r 4) ∧ 5 ≤ (g 4) ∧ (g 4) ≤ 18 ∧
    ((u 4) = 5 → (v 4) = 11 + (carry u (L - 5)) ∧ (r 4) = 2 + 2 * (carry u (L - 5)) + (carry v (L - 5)) ∧
      (g 4) = 5 + 4 * (carry u (L - 5)) + 2 * (carry v (L - 5)) + (carry r (L - 5))) ∧
    ((u 4) = 6 → (v 4) = 13 + (carry u (L - 5)) ∧ (r 4) = 6 + 2 * (carry u (L - 5)) + (carry v (L - 5))) ∧
    ((u 4) = 9 → (v 4) = 9 ∧ (r 4) = 9 ∧ (g 4) = 9 ∧ (carry u (L - 5)) = 0 ∧ (carry v (L - 5)) = 1 ∧ (carry r (L - 5)) = 0))) := by
  exact physical_high_sixteen_fifth_profiles
    u L hu hL hcU hcV hcR hFull hPorts hLower

#print axioms physical_high_sixteen_fifth_profiles
