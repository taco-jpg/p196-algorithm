import P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency

set_option autoImplicit false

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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →
    (
    (
    (
    (
    (
    (
    ((columnSum d L 10, Q (columnSum d L) L 9,
        Q (columnSum d L) L 10, carry (Q (columnSum d L) L) (L - 10)) ∈
      ([
    (0, 5, 7, 0),
    (0, 5, 9, 0),
    (0, 5, 9, 1),
    (0, 5, 10, 1),
    (0, 5, 11, 1),
    (0, 5, 13, 1),
    (0, 5, 14, 1),
    (1, 5, 9, 0),
    (1, 5, 9, 1),
    (1, 5, 15, 1),
    (1, 5, 16, 1),
    (1, 5, 18, 1),
    (1, 6, 0, 0),
    (1, 6, 1, 0),
    (2, 6, 3, 0),
    (2, 6, 4, 0),
    (2, 6, 5, 0),
    (2, 6, 6, 0),
    (2, 6, 8, 0),
    (2, 6, 9, 0),
    (2, 6, 9, 1),
    (2, 6, 10, 1),
    (3, 6, 12, 1),
    (3, 6, 13, 1),
    (3, 6, 14, 1),
    (3, 6, 15, 1),
    (3, 6, 17, 1),
    (3, 6, 18, 1),
    (9, 5, 9, 0),
    (9, 5, 9, 1),
    (9, 6, 0, 0),
    (9, 9, 5, 0),
    (9, 9, 6, 0)
  ] : List (Nat × Nat × Nat × Nat)) ∧
      (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 9 →
        (Q (columnSum d L) L 10 = 5 ∨ Q (columnSum d L) L 10 = 6) ∧
        carry (Q (columnSum d L) L) (L - 10) = 0)) ∧
    (columnSum d L 10 = 9 → columnSum d L 11 ≤ 9) ∧
    Q (columnSum d L) L 9 ≠ 9 ∧
    (Q (columnSum d L) L 9 = 5 ∨ Q (columnSum d L) L 9 = 6) ∧
    (columnSum d L 10, Q (columnSum d L) L 9,
      Q (columnSum d L) L 10, carry (Q (columnSum d L) L) (L - 10)) ∈
      ([
    (0, 5, 7, 0),
    (0, 5, 9, 0),
    (0, 5, 9, 1),
    (0, 5, 10, 1),
    (0, 5, 11, 1),
    (0, 5, 13, 1),
    (0, 5, 14, 1),
    (1, 5, 9, 0),
    (1, 5, 9, 1),
    (1, 5, 15, 1),
    (1, 5, 16, 1),
    (1, 5, 18, 1),
    (1, 6, 0, 0),
    (1, 6, 1, 0),
    (2, 6, 3, 0),
    (2, 6, 4, 0),
    (2, 6, 5, 0),
    (2, 6, 6, 0),
    (2, 6, 8, 0),
    (2, 6, 9, 0),
    (2, 6, 9, 1),
    (2, 6, 10, 1),
    (3, 6, 12, 1),
    (3, 6, 13, 1),
    (3, 6, 14, 1),
    (3, 6, 15, 1),
    (3, 6, 17, 1),
    (3, 6, 18, 1),
    (9, 5, 9, 0),
    (9, 5, 9, 1),
    (9, 6, 0, 0)
      ] : List (Nat × Nat × Nat × Nat))
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 11 = 0 ∧ Q (columnSum d L) L 11 = 7 ∧
      carry (columnSum d L) (L - 12) = 0 ∧
      carry (T (columnSum d L) L) (L - 12) = 0 ∧
      carry (R (columnSum d L) L) (L - 12) = 0 ∧
      columnSum d L 12 ≤ 2)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 →
      Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 12 = 0 ∧ Q (columnSum d L) L 12 = 7 ∧
      carry (columnSum d L) (L - 13) = 1 ∧
      carry (T (columnSum d L) L) (L - 13) = 1 ∧
      carry (R (columnSum d L) L) (L - 13) = 1)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      ((columnSum d L 13 = 17 ∧ T (columnSum d L) L 13 = 15 ∧
        R (columnSum d L) L 13 = 11 ∧ Q (columnSum d L) L 13 = 2 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 18 ∧ T (columnSum d L) L 13 = 17 ∧
        R (columnSum d L) L 13 = 15 ∧ Q (columnSum d L) L 13 = 11 ∧
        carry (columnSum d L) (L - 14) = 1 ∧
        carry (T (columnSum d L) L) (L - 14) = 1 ∧
        carry (R (columnSum d L) L) (L - 14) = 1)) ∧
      nextColumns (Q (columnSum d L) L) L 13 = 9 ∧
      T (nextColumns (Q (columnSum d L) L) L) (L + 1) 13 = 9 ∧
      carry (nextColumns (Q (columnSum d L) L) L) (L + 1 - 14) = 0 ∧
      carry (T (nextColumns (Q (columnSum d L) L) L) (L + 1))
        (L + 1 - 14) = 0)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      columnSum d L 13 = 17 → columnSum d L 14 ≠ 16)
    ) ∧
    (columnSum d L 10 = 9 → Q (columnSum d L) L 9 = 5 →
      Q (columnSum d L) L 10 = 9 →
      carry (Q (columnSum d L) L) (L - 10) = 0 →
      ((columnSum d L 13 = 17 ∧
        columnSum d L 14 = 14 ∧
        T (columnSum d L) L 14 = 9 ∧
        R (columnSum d L) L 14 = 0 ∧
        Q (columnSum d L) L 14 = 2 ∧
        carry (columnSum d L) (L - 15) = 0 ∧
        carry (T (columnSum d L) L) (L - 15) = 1 ∧
        carry (R (columnSum d L) L) (L - 15) = 1 ∧
        carry (Q (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 17 ∧
        columnSum d L 14 = 15 ∧
        T (columnSum d L) L 14 = 12 ∧
        R (columnSum d L) L 14 = 5 ∧
        Q (columnSum d L) L 14 = 11 ∧
        carry (columnSum d L) (L - 15) = 1 ∧
        carry (T (columnSum d L) L) (L - 15) = 0 ∧
        carry (R (columnSum d L) L) (L - 15) = 0 ∧
        carry (Q (columnSum d L) L) (L - 14) = 1) ∨
       (columnSum d L 13 = 18 ∧
        columnSum d L 14 = 16 ∧
        T (columnSum d L) L 14 = 14 ∧
        R (columnSum d L) L 14 = 10 ∧
        Q (columnSum d L) L 14 = 2 ∧
        carry (columnSum d L) (L - 15) = 1 ∧
        carry (T (columnSum d L) L) (L - 15) = 1 ∧
        carry (R (columnSum d L) L) (L - 15) = 1 ∧
        carry (Q (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 18 ∧
        columnSum d L 14 = 17 ∧
        T (columnSum d L) L 14 = 16 ∧
        R (columnSum d L) L 14 = 14 ∧
        Q (columnSum d L) L 14 = 9 ∧
        carry (columnSum d L) (L - 15) = 1 ∧
        carry (T (columnSum d L) L) (L - 15) = 1 ∧
        carry (R (columnSum d L) L) (L - 15) = 0 ∧
        carry (Q (columnSum d L) L) (L - 14) = 0) ∨
       (columnSum d L 13 = 18 ∧
        columnSum d L 14 = 18 ∧
        T (columnSum d L) L 14 = 17 ∧
        R (columnSum d L) L 14 = 15 ∧
        Q (columnSum d L) L 14 = 11 ∧
        carry (columnSum d L) (L - 15) = 0 ∧
        carry (T (columnSum d L) L) (L - 15) = 0 ∧
        carry (R (columnSum d L) L) (L - 15) = 0 ∧
        carry (Q (columnSum d L) L) (L - 14) = 1)) ∧
      (Q (columnSum d L) L 14 ≠ 9 →
        nextColumns (Q (columnSum d L) L) L 14 = 4 ∧
        T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 9 ∧
        carry (nextColumns (Q (columnSum d L) L) L) (L + 1 - 15) = 0 ∧
        carry (T (nextColumns (Q (columnSum d L) L) L) (L + 1)) (L + 1 - 15) = 0) ∧
      (Q (columnSum d L) L 14 = 9 →
        nextColumns (Q (columnSum d L) L) L 14 = 1 ∧
        (T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 3 ∨
          T (nextColumns (Q (columnSum d L) L) L) (L + 1) 14 = 4))) := by
  exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport.actual196_0001000_ten_eight_eighteen_fourteenth_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport.actual196_0001000_ten_eight_eighteen_fourteenth_support
