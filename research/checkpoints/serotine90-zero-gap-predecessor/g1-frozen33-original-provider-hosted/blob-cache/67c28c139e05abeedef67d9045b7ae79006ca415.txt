import P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenFourthThreeObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 3 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 0 := by
  exact ten_three_fifth_ports a b c x y z hc hx hy hz hAB hBC hCG

example
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10)
    (hG : g = 6 ∨ g = 15) :
    a = 15 ∧ b = 11 ∧ c = 3 ∧ x = 0 ∧ y = 1 ∧ z = 0 ∧ g = 6 := by
  exact one_one_zero_sixth_six a b c g x y z ha hx hy hz hA hB hC hAB hBC hCG hG

example
    (a b c g x y z : Nat) (hLower : 8 ≤ a)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 0 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = (b + 1) % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) : g ≤ 1 := by
  exact zero_one_zero_seventh_small a b c g x y z hLower hx hy hz hA hB hC hAB hBC hCG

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
  3 + 10 * (carry r 5 + (10 - 10)) =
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
  3 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧
    u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 1 ∧
    carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 0 := by
  exact physical_ten_three_fifth_ports u L hu hcU hcV hP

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
  3 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1))) (hUpper : u 5 ≤ 15)
    (hG : nextColumns (nextColumns (nextColumns u L) L) L 5 = 6 ∨
      nextColumns (nextColumns (nextColumns u L) L) L 5 = 15) :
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
  3 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧ (let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 15 ∧ v 5 = 11 ∧ r 5 = 3 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 ∧
  nextColumns r L 5 = 6) := by
  exact physical_ten_three_sixth_ports u L hu hL hcU hcV hcR hP hUpper hG

example
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hPrior : (let v := nextColumns u L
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
  3 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧ (let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 15 ∧ v 5 = 11 ∧ r 5 = 3 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 ∧
  nextColumns r L 5 = 6))
    (hLower : 8 ≤ u 6) :
    ((let v := nextColumns u L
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
  3 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧ (let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 15 ∧ v 5 = 11 ∧ r 5 = 3 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 0 ∧
  nextColumns r L 5 = 6)) ∧
    nextColumns (nextColumns (nextColumns u L) L) L 6 ≤ 1 := by
  exact physical_ten_three_seventh_small u L hu hL hcU hcV hcR hPrior hLower

#print axioms ten_three_fifth_ports
#print axioms one_one_zero_sixth_six
#print axioms zero_one_zero_seventh_small
#print axioms physical_ten_three_fifth_ports
#print axioms physical_ten_three_sixth_ports
#print axioms physical_ten_three_seventh_small
