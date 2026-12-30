import P196.Direct196Nongrowth.Earlier000TenNineThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000SecondColumn
open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar
open P196.Direct196Nongrowth.Earlier000TenNineThirdColumn

set_option autoImplicit false
set_option Elab.async false

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9) :
    (let v := nextColumns u L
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
       (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 2))) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     let g := nextColumns r L
     ThirdProfiles (u 2) (v 2) (r 2) (g 2)
       (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3)) ∧
     ((2 ≤ u 2 ∧ u 2 ≤ 4) ∧ g 2 ≤ 17) ∧
     (u 2 ≠ 2 → u 2 ≠ 3 →
      u 2 = 4 ∧
      ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
        r 2 = 17 + carry v (L - 3) ∧
        g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
       (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
        r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
      (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17))) :=
  physical000_ten_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG hG1

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9)
    (hn2 : u 2 ≠ 2) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    u 2 ≠ 3 →
    u 2 = 4 ∧
    ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
      r 2 = 17 + carry v (L - 3) ∧
      g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
     (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
      r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
    (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17) :=
  (physical000_ten_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG hG1).2.2.2 hn2

example
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 1)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) L 1 = 9)
    (hn2 : u 2 ≠ 2) (hn3 : u 2 ≠ 3) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    u 2 = 4 ∧
    ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧
      r 2 = 17 + carry v (L - 3) ∧
      g 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨
     (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧
      r 2 = 9 ∧ carry r (L - 3) = 1 ∧ g 2 = 9)) ∧
    (g 2 = 9 ∨ g 2 = 14 ∨ g 2 = 15 ∨ g 2 = 16 ∨ g 2 = 17) :=
  (physical000_ten_nine_third_profiles u L hu hL hu0 hcU hcV hcR hG hG1).2.2.2 hn2 hn3

#print axioms P196.Direct196Nongrowth.Earlier000TenNineThirdColumn.physical000_ten_nine_third_profiles
