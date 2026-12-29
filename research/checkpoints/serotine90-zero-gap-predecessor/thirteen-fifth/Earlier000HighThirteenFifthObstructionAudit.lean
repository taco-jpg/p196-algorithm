import P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000NineFourthPhysical
open P196.Direct196Nongrowth.Earlier000HighFourthPorts
open P196.Direct196Nongrowth.Earlier000HighThirteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false

example (a b x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hAB : b + 10 * ((a + 1) / 10 + 1) = 2 * a + 1 + x) :
14 ≤ a := by
  exact reverse_one_fifth_lower a b x y hx hy hA hB hAB

#print axioms reverse_one_fifth_lower

example (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 3) :
nextColumns q K 4 ≤ 13 := by
  exact growing_fourth_upper_of_third_three q K hq hK hGrow hThird

#print axioms growing_fourth_upper_of_third_three

example (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hFourth : FourthNineResult u L 13)
    (hPorts : HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 13
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4))) :
FourthNineResult u L 13 ∧
    HighFourthPorts (u 3) (nextColumns u L 3)
      (nextColumns (nextColumns u L) L 3) 13
      (carry u (L - 4)) (carry (nextColumns u L) (L - 4))
      (carry (nextColumns (nextColumns u L) L) (L - 4)) ∧
    14 ≤ u 4 := by
  exact physical000_thirteen_fifth_lower u L hu hL hcU hFourth hPorts

#print axioms physical000_thirteen_fifth_lower
