import P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 12 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 10 ∧ b = 2 ∧ c = 5 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  exact ten_twelve_fifth_ports a b c x y z hc hx hy hz hAB hBC hCG

example
    (a b c g x y z : Nat) (ha : a ≤ 17)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10 + 1) = 2 * b + y)
    (hCG : g + 10 * (c / 10 + 1) = 2 * c + z)
    (hG : g = 6 ∨ g = 15) :
    a = 17 ∧ b = 16 ∧ c = 13 ∧ g = 6 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  exact three_reverse_one_sixth_low_ports a b c g x y z ha hx hy hz hB hC hAB hBC hCG hG

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hP : (let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = 10 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  10 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  12 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1))) :
    let v := nextColumns u L
    let r := nextColumns v L
    (let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = 10 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  10 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  12 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
    u 4 = 10 ∧ v 4 = 2 ∧ r 4 = 5 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 := by
  exact physical_ten_twelve_fifth_ports u L hu hcU hcV hP

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hP : (let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = 10 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  10 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  12 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1))) (hUpper : u 5 ≤ 17)
    (hG5 : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 15) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    (let v := nextColumns u L
  let r := nextColumns v L
  u 3 = 13 ∧ v 3 = 7 ∧ r 3 = 15 ∧
  carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧
  carry r (L - 4) = 10 - 10 ∧
  carry u 4 = 1 ∧ carry v 4 = 0 ∧ carry r 4 = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧
  (9 ≤ u 4 ∧ u 4 ≤ 13) ∧ v 4 ≤ 8 ∧ r 4 ≤ 17 ∧
  1 = (u 4 + carry u (L - 5)) / 10 ∧
  0 = (v 4 + carry v (L - 5)) / 10 ∧
  10 - 10 = (r 4 + carry r (L - 5)) / 10 ∧
  v 4 + 20 = 2 * u 4 + 1 + carry u (L - 5) ∧
  r 4 = 2 * v 4 + carry v (L - 5) ∧
  12 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
    u 4 = 10 ∧ u 5 = 17 ∧ v 5 = 16 ∧ r 5 = 13 ∧ g 5 = 6 ∧
    carry u (L - 6) = 1 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 := by
  exact physical_ten_twelve_sixth_low_ports u L hu hL hcU hcV hcR hP hUpper hG5

#print axioms P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction.ten_twelve_fifth_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction.three_reverse_one_sixth_low_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction.physical_ten_twelve_fifth_ports
#print axioms P196.Direct196Nongrowth.Earlier000TenFourthTwelveObstruction.physical_ten_twelve_sixth_low_ports
