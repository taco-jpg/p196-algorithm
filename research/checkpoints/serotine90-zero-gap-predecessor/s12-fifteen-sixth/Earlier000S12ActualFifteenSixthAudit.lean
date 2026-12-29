import P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

example (t H a : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hH : 6 ≤ H) (haBit : a ≤ 1)
    (hd : Canonical (orbit 196 t) d H)
    (h0 : columnSum d H 0 = 14)
    (h1 : columnSum d H 1 = 2 + 9 * a)
    (h2 : columnSum d H 2 = 2)
    (h3 : columnSum d H 3 = 9) :
    (((((((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)))) ∧
    ((((∃ r R c C,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧ R = H ∧ C = H ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1)) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (((fun (r : Nat → Nat) (L a : Nat) => carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) (columnSum r R) R a ∧
        (fun (r : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) (columnSum r R) R a) ∧
       (fun (c : Nat → Nat) (L a : Nat) => (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) (columnSum c C) C a ∧
       (fun (r c : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) (columnSum r R) (columnSum c C) R a))) ∧
    (∃ r R c C e K,
      Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      (((fun (r : Nat → Nat) (L a : Nat) => carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) (columnSum r R) R a ∧
        (fun (r : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) (columnSum r R) R a) ∧
       (fun (c : Nat → Nat) (L a : Nat) => (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) (columnSum c C) C a ∧
       (fun (r c : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) (columnSum r R) (columnSum c C) R a) ∧
      (fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) (columnSum r R) (columnSum c C)
        (columnSum e K) R K a)) ∧ columnSum d H 4 ≠ 10) ∧ columnSum d H 4 ≠ 12) ∧
  ∃ r R c C e K,
    (Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      (((fun (r : Nat → Nat) (L a : Nat) => carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) (columnSum r R) R a ∧
        (fun (r : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) (columnSum r R) R a) ∧
       (fun (c : Nat → Nat) (L a : Nat) => (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) (columnSum c C) C a ∧
       (fun (r c : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) (columnSum r R) (columnSum c C) R a) ∧
      (fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    (fun (r c e : Nat → Nat) (L K b : Nat) => (b = 14 ∨ b = 15 ∨ b = 16) →
  9 ≤ K ∧
  (fun (b r c x y : Nat) => (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)) b (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧
  (fun (c a eps back inner : Nat) => (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)) (c 4) (e 4) (carry e (K - 3))
    (carry e (K - 4)) (carry e (K - 5)) ∧
  carry e 5 = (e 4 + carry e (K - 3)) / 10 ∧
  (e 4 = 0 ∨ e 4 = 9) ∧
  (b = 14 →
    11 ≤ K ∧ e 3 = 12 ∧ e 4 = 9 ∧ carry e (K - 3) = 1 ∧
    carry e (K - 4) = 0 ∧ carry e (K - 5) = 0 ∧
    carry e 5 = 1 ∧ carry c (L - 5) = 1)) (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
    columnSum d H 4 ≠ 14 ∧
    (∃ r R c C e K,
      ((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      (((fun (r : Nat → Nat) (L a : Nat) => carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) (columnSum r R) R a ∧
        (fun (r : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) (columnSum r R) R a) ∧
       (fun (c : Nat → Nat) (L a : Nat) => (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) (columnSum c C) C a ∧
       (fun (r c : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) (columnSum r R) (columnSum c C) R a) ∧
      (fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    (fun (r c e : Nat → Nat) (L K b : Nat) => (b = 14 ∨ b = 15 ∨ b = 16) →
  9 ≤ K ∧
  (fun (b r c x y : Nat) => (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)) b (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧
  (fun (c a eps back inner : Nat) => (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)) (c 4) (e 4) (carry e (K - 3))
    (carry e (K - 4)) (carry e (K - 5)) ∧
  carry e 5 = (e 4 + carry e (K - 3)) / 10 ∧
  (e 4 = 0 ∨ e 4 = 9) ∧
  (b = 14 →
    11 ≤ K ∧ e 3 = 12 ∧ e 4 = 9 ∧ carry e (K - 3) = 1 ∧
    carry e (K - 4) = 0 ∧ carry e (K - 5) = 0 ∧
    carry e 5 = 1 ∧ carry c (L - 5) = 1)) (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      (fun (r c e : Nat → Nat) (L K b : Nat) =>
(b = 14 ∨ b = 15 ∨ b = 16) →
  (b = 15 ∨ b = 16) ∧ 9 ≤ K ∧
  r 4 = 7 ∧ c 4 = 3 ∧ e 3 = 3 ∧ e 4 = 0 ∧
  carry e (K-3) = 0 ∧ carry e (K-4) = 0 ∧
  carry e 4 = 0 ∧ carry e 5 = 0 ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧ carry c (L-5) = 0 ∧
  ((b = 15 ∧ carry r (L-5) = 0) ∨
   (b = 16 ∧ carry r (L-5) = 1))) (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4))) ∧
    (∃ r R c C e K,
      (((Canonical (orbit 196 (t - 1)) r R ∧
      Canonical (orbit 196 (t - 2)) c C ∧
      Canonical (orbit 196 (t - 3)) e K ∧
      R = H ∧ C = H ∧ K + 1 = H ∧ 5 ≤ K ∧
      nextWidth (columnSum r R) R = H ∧
      (∀ i, i < H → nextColumns (columnSum r R) R i = columnSum d H i) ∧
      nextWidth (columnSum c C) C = R ∧
      (∀ i, i < R → nextColumns (columnSum c C) C i = columnSum r R i) ∧
      nextWidth (columnSum e K) K = C ∧
      (∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i) ∧
      (carry (columnSum r R) R = 0 ∧ nextWidth (columnSum r R) R = R ∧
    (columnSum r R) 0 = 7 ∧ (columnSum r R) 1 = 1 + 4 * a ∧ (columnSum r R) 2 = 1 + 10 * a + 4 * 0 ∧
    carry (columnSum r R) 1 = 0 ∧ carry (columnSum r R) 2 = 0 ∧ carry (columnSum r R) 3 = a ∧
    carry (columnSum r R) (R - 1) = 0 ∧ carry (columnSum r R) (R - 2) = a ∧ carry (columnSum r R) (R - 3) = 0) ∧
      (carry (columnSum c C) C = 0 ∧ nextWidth (columnSum c C) C = C ∧
    (columnSum c C) 0 = 3 ∧ (columnSum c C) 1 = 10 + 2 * a ∧
    carry (columnSum c C) 1 = 0 ∧ carry (columnSum c C) 2 = 1 ∧
    carry (columnSum c C) (C - 1) = 1 ∧ carry (columnSum c C) (C - 2) = 1) ∧
      carry (columnSum e K) K = 1 ∧
      (iterPairs (columnSum c C) C 2).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i) ∧
      (iterPairs (columnSum e K) K 3).1 = H ∧
      (∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i) ∧
      (columnSum c C) 2 = 10 + 5 * a + 2 * 0 ∧
      carry (columnSum c C) (C - 3) = 0 ∧ carry (columnSum c C) 3 = 1 ∧
      (carry (columnSum e K) K = 1 ∧ nextWidth (columnSum e K) K = K + 1 ∧
    (columnSum e K) 0 = 12 ∧ carry (columnSum e K) 1 = 1 ∧
    carry (columnSum e K) (K - 1) ≤ 1 ∧ carry (columnSum e K) (K - 2) ≤ 1 ∧
    a ≤ carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 1 = 7 + 2 * a + 9 * carry (columnSum e K) (K - 1) ∧
    (columnSum e K) 2 = 3 + 3 * a + 2 * 0 + 9 * carry (columnSum e K) (K - 2) ∧
    carry (columnSum e K) 2 = carry (columnSum e K) (K - 1) ∧
    carry (columnSum e K) 3 = carry (columnSum e K) (K - 2)) ∧
      (((fun (r : Nat → Nat) (L a : Nat) => carry r L = 0 ∧ nextWidth r L = L ∧
  r 0 = 7 ∧ r 1 = 1 + 4 * a ∧ r 2 = 1 + 10 * a ∧
  carry r 1 = 0 ∧ carry r 2 = 0 ∧ carry r 3 = a ∧
  carry r (L - 1) = 0 ∧ carry r (L - 2) = a ∧ carry r (L - 3) = 0) (columnSum r R) R a ∧
        (fun (r : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0)) (columnSum r R) R a) ∧
       (fun (c : Nat → Nat) (L a : Nat) => (carry c L = 0 ∧ nextWidth c L = L ∧
   c 0 = 3 ∧ c 1 = 10 + 2 * a ∧
   carry c 1 = 0 ∧ carry c 2 = 1 ∧
   carry c (L - 1) = 1 ∧ carry c (L - 2) = 1) ∧
  (c 2 = 10 + 5 * a ∧ carry c (L - 3) = 0 ∧ carry c 3 = 1)) (columnSum c C) C a ∧
       (fun (r c : Nat → Nat) (L a : Nat) => (r 3 = 4 ∧ carry r 4 = 0 ∧ carry r (L - 4) + a = 1 ∧
    c 3 = 1 ∧ carry c 4 = 0 ∧ carry c (L - 4) = 1) ∨
  (a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
    ((c 3 = 4 ∧ carry c 4 = 0) ∨ (c 3 = 9 ∧ carry c 4 = 1)) ∧
    carry c (L - 4) = 0)) (columnSum r R) (columnSum c C) R a) ∧
      (fun (r c e : Nat → Nat) (L K a : Nat) => a = 1 ∧ r 3 = 9 ∧ carry r 4 = 1 ∧ carry r (L - 4) = 0 ∧
  c 3 = 9 ∧ carry c 4 = 1 ∧ carry c (L - 4) = 0 ∧
  carry e (K - 1) = 1 ∧ e 1 = 18 ∧ carry e 2 = 1 ∧
  e 2 = 6 + 9 * carry e (K - 2) ∧
  e 3 = 3 + 9 * carry e (K - 3) ∧ carry e 4 = carry e (K - 3)) (columnSum r R) (columnSum c C)
        (columnSum e K) R K a) ∧
    (fun (r c e : Nat → Nat) (L K b : Nat) => (b = 14 ∨ b = 15 ∨ b = 16) →
  9 ≤ K ∧
  (fun (b r c x y : Nat) => (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)) b (r 4) (c 4) (carry r (L - 5)) (carry c (L - 5)) ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧
  (fun (c a eps back inner : Nat) => (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)) (c 4) (e 4) (carry e (K - 3))
    (carry e (K - 4)) (carry e (K - 5)) ∧
  carry e 5 = (e 4 + carry e (K - 3)) / 10 ∧
  (e 4 = 0 ∨ e 4 = 9) ∧
  (b = 14 →
    11 ≤ K ∧ e 3 = 12 ∧ e 4 = 9 ∧ carry e (K - 3) = 1 ∧
    carry e (K - 4) = 0 ∧ carry e (K - 5) = 0 ∧
    carry e 5 = 1 ∧ carry c (L - 5) = 1)) (columnSum r R) (columnSum c C)
      (columnSum e K) R K (columnSum d H 4)) ∧
      (fun (r c e : Nat → Nat) (L K b : Nat) =>
(b = 14 ∨ b = 15 ∨ b = 16) →
  (b = 15 ∨ b = 16) ∧ 9 ≤ K ∧
  r 4 = 7 ∧ c 4 = 3 ∧ e 3 = 3 ∧ e 4 = 0 ∧
  carry e (K-3) = 0 ∧ carry e (K-4) = 0 ∧
  carry e 4 = 0 ∧ carry e 5 = 0 ∧
  carry r 5 = 0 ∧ carry c 5 = 0 ∧ carry c (L-5) = 0 ∧
  ((b = 15 ∧ carry r (L-5) = 0) ∨
   (b = 16 ∧ carry r (L-5) = 1))) (columnSum r R) (columnSum c C)
        (columnSum e K) R K (columnSum d H 4)) ∧
      (columnSum d H 4 = 15 →
        (columnSum c C 5 ≤ 4 ∧ columnSum r R 5 ≤ 9 ∧
        columnSum r R 5 = 2 * columnSum c C 5 + carry (columnSum c C) (R - 6) ∧
        columnSum r R 5 + carry (columnSum r R) (R - 6) ≤ 9 ∧
        2 * columnSum c C 5 + carry (columnSum c C) (R - 6) +
          carry (columnSum r R) (R - 6) ≤ 9 ∧
        carry (columnSum c C) 6 = 0 ∧ carry (columnSum r R) 6 = 0))) := by
  exact actual196_s12_fifteen_sixth t H a d ht hH haBit hd h0 h1 h2 h3

#print axioms P196.Direct196Nongrowth.Earlier000S12ActualFifteenSixth.actual196_s12_fifteen_sixth
