import P196.Direct196Nongrowth.Earlier000LowFourFiveFifthObstruction
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000LowFourFiveFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c g x y z : Nat)
    (hP : ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)))
    (hG : g = 4 ∨ g = 5) :
    ((a) ≤ 18 ∧ (x) ≤ 1 ∧ (y) ≤ 1 ∧ (z) ≤ 1 ∧
  1 = ((a) + (x)) / 10 ∧
  0 = ((b) + (y)) / 10 ∧
  1 = ((c) + (z)) / 10 ∧
  (b) + 10 * ((a) / 10 + 1) = 2 * (a) + (x) ∧
  (c) + 10 * (((b) + 1) / 10) = 2 * (b) + 1 + (y) ∧
  (g) + 10 * ((c) / 10 + 1) = 2 * (c) + (z)) ∧
    a = 12 ∧ b = 5 ∧ c = 12 ∧ x = 1 ∧ y = 1 ∧ g = 4 + z := by
  exact low_four_five_fourth_profiles a b c g x y z hP hG

example
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1) (hThird : q 3 ≤ 2) :
    nextColumns q K 4 ≤ 12 := by
  exact growing_fourth_upper_of_third_at_most_two q K hq hK hGrow hThird

example
    (u : Nat → Nat) (L g3 : Nat)
    (hu : Admissible L u) (hL : 5 ≤ L) (hcU : carry u L = 0)
    (hFourth : (  let v := nextColumns u L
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
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1))) (hG : g3 = 4 ∨ g3 = 5) :
    (  let v := nextColumns u L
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
    carry u (L - 4) = 1 ∧ carry v (L - 4) = 0 ∧ carry r (L - 4) = 1)) ∧ u 3 = 12 ∧ 14 ≤ u 4 := by
  exact physical_four_five_fifth_lower u L g3 hu hL hcU hFourth hG

example
    (q u : Nat → Nat) (K L g3 : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
    (hK : 5 ≤ K) (hLK : L = K + 1)
    (hGrowQ : carry q K = 1) (hFlatU : carry u L = 0)
    (hMap : ∀ i, i < L → nextColumns q K i = u i)
    (hQ3 : q 3 = 2) (hFourth : (  let v := nextColumns u L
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
    (hG : g3 = 4 ∨ g3 = 5) : False := by
  exact physical_four_five_impossible q u K L g3 hq hu hK hLK
    hGrowQ hFlatU hMap hQ3 hFourth hG

#print axioms low_four_five_fourth_profiles
#print axioms growing_fourth_upper_of_third_at_most_two
#print axioms physical_four_five_fifth_lower
#print axioms physical_four_five_impossible
