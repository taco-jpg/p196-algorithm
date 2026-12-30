import P196.Direct196Nongrowth.Earlier000SecondColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000SecondColumn

set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 0 = 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    v 0 = 2 ∧ r 0 = 5 ∧
    carry u 1 = 0 ∧ carry v 1 = 0 ∧ carry r 1 = 0 ∧
    carry u (L - 1) = 0 ∧ carry v (L - 1) = 1 ∧
    carry r (L - 1) = g 0 - 10 ∧
    nextWidth u L = L ∧ nextWidth v L = L ∧ nextWidth r L = L ∧
    carry u 2 = 0 ∧ carry v 2 = v 1 / 10 ∧ carry r 2 = r 1 / 10 ∧
    0 = (u 1 + carry u (L - 2)) / 10 ∧
    1 = (v 1 + carry v (L - 2)) / 10 ∧
    g 0 = 10 + (r 1 + carry r (L - 2)) / 10 ∧
    SecondEquations (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) ∧
    SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
      (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2)) :=
  physical000_second_profiles u L hu hL hu0 hcU hcV hcR hG

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 2 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9) :
    let v := nextColumns u L
    let r := nextColumns v L
    u 1 = 6 ∧ v 1 = 12 ∧ r 1 = 4 ∧
    carry u (L - 2) = 0 ∧ carry v (L - 2) = 0 ∧ carry r (L - 2) = 1 ∧
    carry u 2 = 0 ∧ carry v 2 = 1 ∧ carry r 2 = 0 :=
  physical000_ten_nine_profile u L hu hL hu0 hcU hcV hcR hG hG1

#print axioms P196.Direct196Nongrowth.Earlier000SecondColumn.physical000_second_profiles
#print axioms P196.Direct196Nongrowth.Earlier000SecondColumn.physical000_ten_nine_profile
