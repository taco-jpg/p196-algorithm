import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false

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
    (columnSum d L 10, Q (columnSum d L) L 9, Q (columnSum d L) L 10,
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
      (16, 4, 0, 0),
      (16, 4, 1, 0),
      (16, 4, 2, 0),
      (17, 4, 3, 0),
      (17, 4, 5, 0),
      (17, 4, 6, 0),
      (17, 4, 7, 0),
      (17, 4, 8, 0),
      (17, 4, 9, 1),
      (17, 4, 10, 1),
      (18, 4, 11, 1),
      (18, 4, 12, 1),
      (18, 4, 14, 1),
      (18, 4, 15, 1),
      (18, 4, 16, 1),
      (18, 4, 17, 1)
    ] ∧ columnSum d L 10 ≠ 15 ∧
    (columnSum d L 10 = 17 → Q (columnSum d L) L 9 = 4 →
      Q (columnSum d L) L 10 = 9 → carry (Q (columnSum d L) L) (L - 10) = 1) :=
  P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport.actual196_0001000_ten_eight_seventeen_eleventh_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport.actual196_0001000_ten_eight_seventeen_eleventh_support
