import P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical
set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 8 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hU6 : u 6 = 5)
    (hV6 : nextColumns u L 6 = 12)
    (hR6 : nextColumns (nextColumns u L) L 6 = 5)
    (hUB7 : carry u (L - 7) = 1)
    (hVB7 : carry (nextColumns u L) (L - 7) = 1)
    (hRB7 : carry (nextColumns (nextColumns u L) L) (L - 7) = 0)
    (hUpper : u 7 ≤ 11) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    u 7 = 9 ∧ v 7 = 9 ∧ r 7 = 0 ∧
    carry u (L - 8) = 1 ∧ carry v (L - 8) = 1 ∧
    (g 7 = 0 ∨ g 7 = 1) ∧ carry r (L - 8) = g 7 :=
  physical_six_ten_seventh_nines u L hu hL hcU hcV hcR hU6 hV6 hR6 hUB7 hVB7 hRB7 hUpper

#print axioms P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhPhysical.physical_six_ten_seventh_nines
