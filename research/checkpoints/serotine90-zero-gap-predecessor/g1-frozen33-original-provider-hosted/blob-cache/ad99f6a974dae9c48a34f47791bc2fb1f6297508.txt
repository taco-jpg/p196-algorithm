import P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

example
    (q s x y z low v a : Nat)
    (hCases : ((10 = 9 ∧
    ((q = 6 ∧ s = 12 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 15 ∧ s = 17 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (10 = 10 ∧
    ((q = 7 ∧ s = 13 ∧ x = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 16 ∧ s = 17 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (10 = 11 ∧
    ((q = 8 ∧ s = 13 ∧ x = 0 ∧ z = 1 ∧ low = 0) ∨
     (q = 17 ∧ s = 18 ∧ x = 1 ∧ z = 0 ∧ low = 1))) ∨
  (10 = 12 ∧
    ((q = 9 ∧ s = 14 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ low = 0) ∨
     (q = 18 ∧ s = 18 ∧ x = 1 ∧ z = 1 ∧ low = 1))) ∨
  (10 = 13 ∧ q = 9 ∧ s = 14 ∧ x = 1 ∧ y = 1 ∧ z = 0 ∧ low = 0)))
    (hy : y ≤ 1) (ha : a ≤ 18)
    (hEq : v = (a + low) % 10 + (q + y) % 10) :
    v ≤ 17 ∧ (v = 17 → q = 7 ∧ low = 0 ∧ a = 9 ∧ y = 1) := by
  exact ten_ancestor_sixth_digit_window q s x y z low v a hCases hy ha hEq

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hq : Admissible K q) (hu : Admissible L u)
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
    (hK : 6 ≤ K) (hU4 : u 4 = 10) :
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
    u 5 ≤ 17 ∧ (u 5 = 17 → carry u (L - 6) = 0) := by
  exact physical_ten_ancestor_sixth_window s q u J K L hq hu hHistory hAncestor hK hU4

#print axioms P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry.ten_ancestor_sixth_digit_window
#print axioms P196.Direct196Nongrowth.Earlier000TenAncestorSeventeenCarry.physical_ten_ancestor_sixth_window
