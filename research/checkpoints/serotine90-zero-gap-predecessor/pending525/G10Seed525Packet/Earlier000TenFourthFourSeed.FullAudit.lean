import P196.Direct196Nongrowth.Earlier000TenFourthFourSeed

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenFourthFourSeed
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (a b c x y z : Nat) (hc : c ≤ 9)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hAB : b + 20 = 2 * a + 1 + x)
    (hBC : c = 2 * b + y)
    (hCG : 4 + 10 * ((c + 1) / 10) = 2 * c + 1 + z) :
    a = 9 ∧ b = 0 ∧ c = 1 ∧ x = 1 ∧ y = 1 ∧ z = 1 := by
  exact ten_four_fifth_ports a b c x y z hc hx hy hz hAB hBC hCG

example
    (a b c g x y z : Nat) (ha : a ≤ 15)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 1 = (c + z) / 10)
    (hAB : b = (a + 1) % 10 + (a + x) % 10)
    (hBC : c = b % 10 + (b + y) % 10)
    (hCG : g = c % 10 + (c + z) % 10) :
    a = 14 ∧ b = 9 ∧ c = 9 ∧ x = 0 ∧ y = 1 ∧ z = 1 ∧ g = 9 := by
  exact three_reverse_one_sixth_nine a b c g x y z ha hx hy hz hA hB hC hAB hBC hCG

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
  4 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1))) :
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
  4 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧ (let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 1 ∧
  carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0) := by
  exact physical_ten_four_fifth_ports u L hu hcU hcV hP

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)))
    (hAncestor : (s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  (((u 4) = 9 ∧
    (((q 4) = 6 ∧ (s 4) = 12 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 0) ∨
     ((q 4) = 15 ∧ (s 4) = 17 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 10 ∧
    (((q 4) = 7 ∧ (s 4) = 13 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0) ∨
     ((q 4) = 16 ∧ (s 4) = 17 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 11 ∧
    (((q 4) = 8 ∧ (s 4) = 13 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 0) ∨
     ((q 4) = 17 ∧ (s 4) = 18 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 12 ∧
    (((q 4) = 9 ∧ (s 4) = 14 ∧ (carry q (K - 4)) = 0 ∧ (carry q (K - 5)) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0) ∨
     ((q 4) = 18 ∧ (s 4) = 18 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 13 ∧ (q 4) = 9 ∧ (s 4) = 14 ∧ (carry q (K - 4)) = 1 ∧ (carry q (K - 5)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)))
    (hJ : 6 ≤ J) (hU4 : u 4 = 9)
    (hSUpper : s 5 ≤ s 4 + 1) :
    (3 ≤ K ∧ 3 ≤ J ∧
    L = K + 1 ∧ K = J ∧
    (∀ i, i < L → nextColumns q K i = u i) ∧
    (∀ i, i < K → nextColumns s J i = q i) ∧
    (iterPairs s J 2).1 = L ∧
    (∀ i, i < L → (iterPairs s J 2).2 i = u i) ∧
    (carry q K = 1 ∧ nextWidth q K = K+1 ∧
    q 0 = 10 ∧ q 1 = 14 ∧ q 2 = 9 ∧
    carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (K-1) = 1 ∧ carry q (K-2) = 0 ∧ carry q (K-3) = 0) ∧ (carry s J = 0 ∧ nextWidth s J = J ∧
    s 0 = 5 ∧ s 1 = 7 ∧ s 2 = 4 ∧
    carry s 1 = 0 ∧ carry s 2 = 0 ∧ carry s 3 = 0 ∧
    carry s (J - 1) = 0 ∧ carry s (J - 2) = 0 ∧
    carry s (J - 3) = 1)) ∧ (s 3 = 11 ∧ q 3 = 3 ∧ carry s 4 = 1 ∧ carry q 4 = 0 ∧
  carry s (J - 4) = 1 ∧ carry s 5 = 1 ∧
  carry q (K - 4) = (q 4 + carry q (K - 5)) / 10 ∧
  q 4 + 20 = 2 * s 4 + 1 + carry s (J - 5) ∧
  u 4 = q 4 % 10 + (3 + carry q (K - 4)) % 10 ∧
  (((u 4) = 9 ∧
    (((q 4) = 6 ∧ (s 4) = 12 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 0) ∨
     ((q 4) = 15 ∧ (s 4) = 17 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 10 ∧
    (((q 4) = 7 ∧ (s 4) = 13 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0) ∨
     ((q 4) = 16 ∧ (s 4) = 17 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 11 ∧
    (((q 4) = 8 ∧ (s 4) = 13 ∧ (carry q (K - 4)) = 0 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 0) ∨
     ((q 4) = 17 ∧ (s 4) = 18 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 12 ∧
    (((q 4) = 9 ∧ (s 4) = 14 ∧ (carry q (K - 4)) = 0 ∧ (carry q (K - 5)) = 0 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0) ∨
     ((q 4) = 18 ∧ (s 4) = 18 ∧ (carry q (K - 4)) = 1 ∧ (carry s (J - 5)) = 1 ∧ (carry q 5) = 1))) ∨
  ((u 4) = 13 ∧ (q 4) = 9 ∧ (s 4) = 14 ∧ (carry q (K - 4)) = 1 ∧ (carry q (K - 5)) = 1 ∧ (carry s (J - 5)) = 0 ∧ (carry q 5) = 0)) ∧
  ((q 4 = 17 ∨ q 4 = 18) → s 4 = 18)) ∧
      u 5 ≤ 15 := by
  exact physical_nine_ancestor_sixth_upper s q u J K L hs hq hHistory hAncestor hJ hU4 hSUpper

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
  4 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1))) (hUpper : u 5 ≤ 15) :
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
  4 + 10 * (carry r 5 + (10 - 10)) =
    2 * r 4 + 1 + carry r (L - 5) ∧
  (10 = 10 → (u 4 = 9 ∨ u 4 = 10 ∨ u 4 = 11) ∧ r 4 ≤ 9) ∧
  (10 = 11 → (u 4 = 11 ∨ u 4 = 12 ∨ u 4 = 13) ∧
    9 ≤ r 4 ∧ carry r 5 = 1)) ∧ (let v := nextColumns u L
  let r := nextColumns v L
  u 4 = 9 ∧ v 4 = 0 ∧ r 4 = 1 ∧
  carry u (L - 5) = 1 ∧ carry v (L - 5) = 1 ∧ carry r (L - 5) = 1 ∧
  carry u 5 = 1 ∧ carry v 5 = 0 ∧ carry r 5 = 0)) ∧
      (let v := nextColumns u L
  let r := nextColumns v L
  u 5 = 14 ∧ v 5 = 9 ∧ r 5 = 9 ∧
  carry u (L - 6) = 0 ∧ carry v (L - 6) = 1 ∧ carry r (L - 6) = 1 ∧
  nextColumns r L 5 = 9) := by
  exact physical_ten_four_sixth_nine u L hu hL hcU hcV hcR hP hUpper

#print axioms ten_four_fifth_ports
#print axioms three_reverse_one_sixth_nine
#print axioms physical_ten_four_fifth_ports
#print axioms physical_nine_ancestor_sixth_upper
#print axioms physical_ten_four_sixth_nine
