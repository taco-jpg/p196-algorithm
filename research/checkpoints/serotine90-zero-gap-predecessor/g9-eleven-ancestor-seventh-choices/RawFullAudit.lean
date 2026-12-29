import P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSixthPorts
open P196.Direct196Nongrowth.Earlier000NineThirteenFourSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c g x y z : Nat) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAReverse : 0 = (a + x) / 10)
    (hBReverse : 1 = (b + y) / 10)
    (hCReverse : 0 = (c + z) / 10)
    (hAB : b = a % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = (c + 1) % 10 + (c + z) % 10)
    (hG : 9 ≤ g) :
    a = 5 ∨ a = 6 ∨ a = 7 := by
  exact flat_seventh_five_six_seven a b c g x y z hx hy hz hAReverse hBReverse hCReverse hAB hBC hCG hG

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : NineThirteenFourUpstream u L)
    (hG6 : 9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6) :
    NineThirteenFourUpstream u L ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) := by
  exact physical_nine_thirteen_four_seventh_choices u L hu hL hcU hcV hcR hOld hG6

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hOld : (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  (u) 4 = 7 ∧ (u) 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry (u) 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry (u) ((L) - 5) = 0 ∧ carry v ((L) - 5) = 1 ∧ carry r ((L) - 5) = 1 ∧
  carry (u) 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry (u) ((L) - 6) = 0 ∧ carry v ((L) - 6) = 1 ∧ carry r ((L) - 6) = 0))
    (hG6 : 9 ≤ nextColumns (nextColumns (nextColumns u L) L) L 6) :
    (let v := nextColumns (u) (L)
  let r := nextColumns v (L)
  (u) 4 = 7 ∧ (u) 5 = 8 ∧ v 4 = 15 ∧ r 4 = 11 ∧ v 5 = 16 ∧ r 5 = 14 ∧
  carry (u) 5 = 0 ∧ carry v 5 = 1 ∧ carry r 5 = 1 ∧
  carry (u) ((L) - 5) = 0 ∧ carry v ((L) - 5) = 1 ∧ carry r ((L) - 5) = 1 ∧
  carry (u) 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 1 ∧
  carry (u) ((L) - 6) = 0 ∧ carry v ((L) - 6) = 1 ∧ carry r ((L) - 6) = 0) ∧ (u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) := by
  exact physical_nine_thirteen_four_seventh_choices u L hu hL hcU hcV hcR hOld hG6

#print axioms flat_seventh_five_six_seven
#print axioms physical_nine_thirteen_four_seventh_choices
