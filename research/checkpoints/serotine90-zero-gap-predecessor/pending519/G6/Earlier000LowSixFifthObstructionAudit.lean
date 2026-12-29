import P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000LowSixFifthObstruction
set_option autoImplicit false
set_option Elab.async false

example
    (a b c g x y z : Nat)
    (hP : ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z))) (hG : g = 6) :
    ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)) ∧
    a = 13 ∧ b = 6 ∧ c = 13 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  exact low_six_fourth_profiles a b c g x y z hP hG

example
    (a b c x y z : Nat) (hLower : 3 ≤ a)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10) : False := by
  exact zero_reverse_triple_impossible a b c x y z hLower hA hB hC hAB hBC

example
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 = 3) :
    3 ≤ nextColumns q K 4 := by
  exact growing_fourth_lower_of_third_three q K hq hK hGrow hThird

example
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hFourth : (let v := nextColumns u L
  let r := nextColumns v L
  v 2 = 9 ∧ r 2 = 9 ∧
  carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ carry r (L - 3) = 1 ∧
  carry u 3 = 0 ∧ carry v 3 = 1 ∧ carry r 3 = 0 ∧
  ((u 3) ≤ 18 ∧ (carry u (L - 4)) ≤ 1 ∧ (carry v (L - 4)) ≤ 1 ∧ (carry r (L - 4)) ≤ 1 ∧
  1 = ((u 3) + (carry u (L - 4))) / 10 ∧
  0 = ((v 3) + (carry v (L - 4))) / 10 ∧
  1 = ((r 3) + (carry r (L - 4))) / 10 ∧
  (v 3) + 10 * ((u 3) / 10 + 1) = 2 * (u 3) + (carry u (L - 4)) ∧
  (r 3) + 10 * (((v 3) + 1) / 10) = 2 * (v 3) + 1 + (carry v (L - 4)) ∧
  (g3) + 10 * ((r 3) / 10 + 1) = 2 * (r 3) + (carry r (L - 4))) ∧
  (u 3 = 9 ∨ u 3 = 12 ∨ u 3 = 13 ∨ u 3 = 14) ∧ g3 ≤ 17 ∧
  (u 3 = 9 →
    v 3 = 9 ∧ r 3 = 9 ∧ g3 = 9 ∧
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)))
    (hG : g3 = 6) (hLower : 3 ≤ u 4) : False := by
  exact physical_six_impossible u L g3 hu hL hcU hcV hFourth hG hLower

#print axioms low_six_fourth_profiles
#print axioms zero_reverse_triple_impossible
#print axioms growing_fourth_lower_of_third_three
#print axioms physical_six_impossible
