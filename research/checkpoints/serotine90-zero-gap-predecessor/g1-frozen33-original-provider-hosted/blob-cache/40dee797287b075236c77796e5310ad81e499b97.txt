import P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenThreeAncestorSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (s q x y z : Nat) (hs : s ≤ 13)
    (hx : x ≤ 1) (hz : z ≤ 1)
    (hS : 1 = (s + x) / 10)
    (hSQ : q = (s + 1) % 10 + (s + x) % 10)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = q % 10 + (6 + y) % 10) : False := by
  exact six_source_fifteen_impossible s q x y z hs hx hz hS hSQ hQ hQU

example
    (q y z : Nat) (hq : q ≤ 18) (hy : y ≤ 1) (hz : z ≤ 1)
    (hQ : y = (q + z) / 10)
    (hQU : 15 = (q + 1) % 10 + (15 + y) % 10) :
    q = 18 ∧ y = 1 := by
  exact fifteen_growing_source_eighteen q y z hq hy hz hQ hQU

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
    (hJ : 7 ≤ J) (hU4 : u 4 = 9) (hU5 : u 5 = 15)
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
    q 4 = 15 ∧ s 4 = 17 ∧ q 5 = 18 ∧
    carry q (K - 5) = 1 ∧ carry q 6 = 1 ∧ 8 ≤ u 6 := by
  exact physical_nine_fifteen_ancestor_seventh_lower s q u J K L hs hq hHistory hAncestor hJ hU4 hU5 hSUpper

#print axioms six_source_fifteen_impossible
#print axioms fifteen_growing_source_eighteen
#print axioms physical_nine_fifteen_ancestor_seventh_lower
