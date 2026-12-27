import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn


example
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
    (
    (
    (
    ((((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 15, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (11, 2, 2, 0),
      (12, 2, 3, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 11, 1),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 0),
      (14, 1, 9, 1),
      (14, 2, 0, 0),
      (17, 4, 5, 0),
      (18, 4, 14, 1)
    ] ∧ columnSum d L 10 ≠ 15 ∧
      (columnSum d L 10 = 17 → Q (columnSum d L) L 9 = 4 →
        Q (columnSum d L) L 10 = 9 → carry (Q (columnSum d L) L) (L - 10) = 1)) ∧
    (Q (columnSum d L) L 9 = 4 →
      ((nextColumns (Q (columnSum d L) L) L 10 = 9 ∨ nextColumns (Q (columnSum d L) L) L 10 = 14) ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 10) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 10) = 1 ∧
      carry (nextColumns (Q (columnSum d L) L) L) ((L + 1) - 11) = 1 ∧
      carry (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) ((L + 1) - 11) = 1 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1) 9 = 9 ∧
      nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1) 10 = 9 ∧
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1) 9 = 9 ∧
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1) 10 = 9) ∧
      ((columnSum d L 10, columnSum d L 11, Q (columnSum d L) L 11,
        carry (columnSum d L) (L - 12), carry (T (columnSum d L) L) (L - 12),
        carry (R (columnSum d L) L) (L - 12)) ∈
      [
        (17, 4, 4, 1, 0, 1),
        (17, 5, 9, 0, 1, 0),
        (17, 5, 13, 1, 1, 0),
        (17, 6, 9, 1, 0, 0),
        (17, 6, 18, 0, 1, 1),
        (18, 7, 4, 0, 0, 1),
        (18, 8, 13, 0, 1, 0),
        (18, 8, 18, 1, 1, 1)
      ]))) ∧
    ((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 15, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (11, 2, 2, 0),
      (12, 2, 3, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 11, 1),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 0),
      (14, 1, 9, 1),
      (14, 2, 0, 0)
    ]) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    ((columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
      carry (Q (columnSum d L) L) (L - 10)) ∈
    [
      (11, 1, 9, 0),
      (11, 1, 9, 1),
      (11, 1, 17, 1),
      (11, 1, 18, 1),
      (11, 2, 0, 0),
      (12, 2, 4, 0),
      (12, 2, 5, 0),
      (13, 2, 12, 1),
      (13, 2, 13, 1),
      (13, 2, 14, 1),
      (14, 1, 9, 1),
      (14, 2, 0, 0)
    ]) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → (
  (columnSum d L) 11 = 9 ∧ (columnSum d L) 12 = 9 ∧
  T (columnSum d L) L 11 = 9 ∧ T (columnSum d L) L 12 = 9 ∧
  R (columnSum d L) L 11 = 9 ∧ R (columnSum d L) L 12 = 9 ∧
  carry (columnSum d L) (L - 12) = 0 ∧ carry (columnSum d L) (L - 13) = 0 ∧
  carry (T (columnSum d L) L) (L - 12) = 0 ∧ carry (T (columnSum d L) L) (L - 13) = 0 ∧
  ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 11 = 9 ∧ Q (columnSum d L) L 12 = 9 ∧
      carry (R (columnSum d L) L) (L - 12) = 0 ∧ carry (R (columnSum d L) L) (L - 13) = 0) ∨
   (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 11 = 0 ∧ Q (columnSum d L) L 12 = 0 ∧
      carry (R (columnSum d L) L) (L - 12) = 1 ∧ carry (R (columnSum d L) L) (L - 13) = 1))
    ))
    ) ∧
    (columnSum d L 10 = 14 →
      (columnSum d L) 13 = 9 ∧ T (columnSum d L) L 13 = 9 ∧ R (columnSum d L) L 13 = 9 ∧
      carry (columnSum d L) (L - 14) = 0 ∧ carry (T (columnSum d L) L) (L - 14) = 0 ∧
      ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 13 = 9 ∧
          carry (R (columnSum d L) L) (L - 14) = 0) ∨
       (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 13 = 0 ∧
          carry (R (columnSum d L) L) (L - 14) = 1)))
    ) ∧
    (columnSum d L 10 = 14 → (
((((columnSum d L) 14 = 4 ∨ (columnSum d L) 14 = 9) ∧ T (columnSum d L) L 14 = 9 ∧ R (columnSum d L) L 14 = 9 ∧
    carry (columnSum d L) (L - 15) = 0 ∧ carry (T (columnSum d L) L) (L - 15) = 0 ∧
    ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 14 = 9 ∧ carry (R (columnSum d L) L) (L - 15) = 0) ∨
     (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 14 = 0 ∧ carry (R (columnSum d L) L) (L - 15) = 1))) ∨
   ((columnSum d L) 14 = 3 ∧ Q (columnSum d L) L 9 = 2 ∧
    T (columnSum d L) L 14 = 7 + carry (columnSum d L) (L - 15) ∧
    R (columnSum d L) L 14 = 15 + 2 * carry (columnSum d L) (L - 15) + carry (T (columnSum d L) L) (L - 15) ∧
    Q (columnSum d L) L 14 = 11 + 4 * carry (columnSum d L) (L - 15) +
      2 * carry (T (columnSum d L) L) (L - 15) + carry (R (columnSum d L) L) (L - 15)))
    ))
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 9 →
    ∃ (a p : Nat → Nat) (V W j base delta : Nat),
    Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
    15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
    carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
    (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
    (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = (columnSum d L) i) ∧
    15 ≤ j ∧ j < W - 1 ∧ (base = 4 ∨ base = 5) ∧ delta ≤ 1 ∧
    ((columnSum p W) ((j) - 1) = (base) + 9 * carry (columnSum p W) (W - ((j) - 1)) ∧
      carry (columnSum p W) (j) = carry (columnSum p W) (W - ((j) - 1)) ∧
      carry (columnSum d L) (j) = 1 ∧ carry (T (columnSum d L) L) (j) = 1 ∧ carry (R (columnSum d L) L) (j) = 1 ∧
      carry (columnSum d L) (L - (j)) = 0 ∧ carry (T (columnSum d L) L) (L - (j)) = 0 ∧
      carry (R (columnSum d L) L) (L - (j)) = delta) ∧
    ((Q (columnSum d L) L 9 = 1 ∧ delta = 0) ∨ (Q (columnSum d L) L 9 = 2 ∧ delta = 1)) ∧
    (∀ k, 15 ≤ k → k < j →
      (columnSum d L) k = 9 ∧ T (columnSum d L) L k = 9 ∧ R (columnSum d L) L k = 9 ∧ Q (columnSum d L) L k = (9 + delta) % 10 ∧
      ∃ b, (b = 4 ∨ b = 5) ∧ ((columnSum p W) ((k) - 1) = (b) + 9 * carry (columnSum p W) (W - ((k) - 1)) ∧
      carry (columnSum p W) (k) = carry (columnSum p W) (W - ((k) - 1)) ∧
      carry (columnSum d L) (k) = 1 ∧ carry (T (columnSum d L) L) (k) = 1 ∧ carry (R (columnSum d L) L) (k) = 1 ∧
      carry (columnSum d L) (L - (k)) = 0 ∧ carry (T (columnSum d L) L) (L - (k)) = 0 ∧
      carry (R (columnSum d L) L) (L - (k)) = delta) ∧
        ((columnSum p W) ((k + 1) - 1) = (9 - b) + 9 * carry (columnSum p W) (W - ((k + 1) - 1)) ∧
      carry (columnSum p W) (k + 1) = carry (columnSum p W) (W - ((k + 1) - 1)) ∧
      carry (columnSum d L) (k + 1) = 1 ∧ carry (T (columnSum d L) L) (k + 1) = 1 ∧ carry (R (columnSum d L) L) (k + 1) = 1 ∧
      carry (columnSum d L) (L - (k + 1)) = 0 ∧ carry (T (columnSum d L) L) (L - (k + 1)) = 0 ∧
      carry (R (columnSum d L) L) (L - (k + 1)) = delta)) ∧
    ((columnSum d L) j = 3 ∨ (columnSum d L) j = 4) ∧ (base = 5 → (columnSum d L) j = 4) ∧
    ((columnSum p W) j = 0 ∨ (columnSum p W) j = 9) ∧ (((columnSum d L) j = 4 ∧ T (columnSum d L) L j = 9 ∧ R (columnSum d L) L j = 9 ∧
      carry (columnSum d L) (L - (j + 1)) = 0 ∧ carry (T (columnSum d L) L) (L - (j + 1)) = 0 ∧
      carry (R (columnSum d L) L) (L - (j + 1)) = delta ∧ Q (columnSum d L) L j = (9 + delta) % 10) ∨
     ((columnSum d L) j = 3 ∧ delta = 1 ∧
      T (columnSum d L) L j = 7 + carry (columnSum d L) (L - (j + 1)) ∧
      R (columnSum d L) L j = 15 + 2 * carry (columnSum d L) (L - (j + 1)) +
        carry (T (columnSum d L) L) (L - (j + 1)) ∧
      Q (columnSum d L) L j = 11 + 4 * carry (columnSum d L) (L - (j + 1)) +
        2 * carry (T (columnSum d L) L) (L - (j + 1)) + carry (R (columnSum d L) L) (L - (j + 1))))) :=
  P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture.actual196_0001000_ten_eight_seventeen_fourteen_nine_first_departure
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture.actual196_0001000_ten_eight_seventeen_fourteen_nine_first_departure
