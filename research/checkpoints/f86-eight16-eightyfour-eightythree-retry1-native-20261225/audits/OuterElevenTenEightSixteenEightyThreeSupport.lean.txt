import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency

set_option autoImplicit false
set_option maxRecDepth 1024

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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →
    17 ≤ L ∧ columnSum d L 6 = 3 ∧ Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧
    Q (columnSum d L) L 8 = 9 ∧ carry (Q (columnSum d L) L) 9 = 0 ∧
    9 ≤ columnSum d L 10 ∧ columnSum d L 10 ≤ 18 ∧
    ((columnSum d L 10 = 9 ∧ Q (columnSum d L) L 9 = 10) ∨ (columnSum d L 10 = 9 ∧ Q (columnSum d L) L 9 = 11) ∨
  (columnSum d L 10 = 11 ∧ Q (columnSum d L) L 9 = 14) ∨ (columnSum d L 10 = 12 ∧ Q (columnSum d L) L 9 = 14) ∨ (columnSum d L 10 = 13 ∧ Q (columnSum d L) L 9 = 14) ∨
  (columnSum d L 10 = 14 ∧ Q (columnSum d L) L 9 = 14) ∨ (columnSum d L 10 = 14 ∧ Q (columnSum d L) L 9 = 15) ∨
  (columnSum d L 10 = 15 ∧ Q (columnSum d L) L 9 = 15) ∨ (columnSum d L 10 = 16 ∧ Q (columnSum d L) L 9 = 15) ∨ (columnSum d L 10 = 16 ∧ Q (columnSum d L) L 9 = 16) ∨
  (columnSum d L 10 = 17 ∧ Q (columnSum d L) L 9 = 16) ∨ (columnSum d L 10 = 18 ∧ Q (columnSum d L) L 9 = 16)) ∧
    (((columnSum d L 10) = 9 ∧ (columnSum d L 11) ≤ 11) ∨
  ((columnSum d L 10) = 11 ∧ 2 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 13) ∨
  ((columnSum d L 10) = 12 ∧ 5 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 14) ∨
  ((columnSum d L 10) = 13 ∧ 6 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 15) ∨
  ((columnSum d L 10) = 14 ∧ 7 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 16) ∨
  ((columnSum d L 10) = 15 ∧ 8 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 17) ∨
  ((columnSum d L 10) = 16 ∧ 9 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 18) ∨
  ((columnSum d L 10) = 17 ∧ 15 ≤ (columnSum d L 11) ∧ (columnSum d L 11) ≤ 18) ∨
  ((columnSum d L 10) = 18 ∧ ((columnSum d L 11) ≤ 7 ∨ (columnSum d L 11) = 9))) ∧
    ((columnSum d L 10) = 18 → (columnSum d L 11) ≤ 9) ∧
    (((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 10 ∧
      (((columnSum d L 11) = 1 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 2 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 3 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 9))) ∨
    ((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 11 ∧
      (((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 0))) ∨
    ((columnSum d L 10) = 11 ∧ (Q (columnSum d L) L 9) = 14 ∧
      (((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 9))) ∨
    ((columnSum d L 10) = 12 ∧ (Q (columnSum d L) L 9) = 14 ∧
      (((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 5) ∨
      ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 5) ∨
      ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 5) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 5) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 6) ∨
      ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 6) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 6) ∨
      ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 7) ∨
      ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 7) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 9))) ∨
    ((columnSum d L 10) = 13 ∧ (Q (columnSum d L) L 9) = 14 ∧
      (((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 14) ∨
      ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 14) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 14) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 15) ∨
      ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 15) ∨
      ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 15) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 15) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 16) ∨
      ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 16))) ∨
    ((columnSum d L 10) = 14 ∧ (Q (columnSum d L) L 9) = 14 ∧
      (((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 9))) ∨
    ((columnSum d L 10) = 14 ∧ (Q (columnSum d L) L 9) = 15 ∧
      (((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 1) ∨
      ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 1) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 3) ∨
      ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 3) ∨
      ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 3) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 3) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 4) ∨
      ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 5))) ∨
    ((columnSum d L 10) = 15 ∧ (Q (columnSum d L) L 9) = 15 ∧
      (((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 8) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 10) ∨
      ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 10) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 10) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 17 ∧ (Q (columnSum d L) L 10) = 13))) ∨
    ((columnSum d L 10) = 16 ∧ (Q (columnSum d L) L 9) = 15 ∧
      (((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 14) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 15) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 18) ∨
      ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 18) ∨
      ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 18))) ∨
    ((columnSum d L 10) = 16 ∧ (Q (columnSum d L) L 9) = 16 ∧
      (((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 0) ∨
      ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 0))) ∨
    ((columnSum d L 10) = 17 ∧ (Q (columnSum d L) L 9) = 16 ∧
      (((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 17 ∧ (Q (columnSum d L) L 10) = 9) ∨
      ((columnSum d L 11) = 18 ∧ (Q (columnSum d L) L 10) = 9))) ∨
    ((columnSum d L 10) = 18 ∧ (Q (columnSum d L) L 9) = 16 ∧
      (((columnSum d L 11) = 1 ∧ (Q (columnSum d L) L 10) = 11) ∨
      ((columnSum d L 11) = 2 ∧ (Q (columnSum d L) L 10) = 11) ∨
      ((columnSum d L 11) = 3 ∧ (Q (columnSum d L) L 10) = 11) ∨
      ((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 12) ∨
      ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 13) ∨
      ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 12)))) ∧
    (((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 10 ∧
    (((columnSum d L 11) = 1 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 2 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 3 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 9))) ∨
  ((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 11 ∧
    (((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 0))) ∨
  ((columnSum d L 10) = 11 ∧ (Q (columnSum d L) L 9) = 14 ∧
    (((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 9))) ∨
  ((columnSum d L 10) = 12 ∧ (Q (columnSum d L) L 9) = 14 ∧
    (((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 5) ∨
  ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 5) ∨
  ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 5) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 5) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 6) ∨
  ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 6) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 6) ∨
  ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 7) ∨
  ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 7) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 9))) ∨
  ((columnSum d L 10) = 13 ∧ (Q (columnSum d L) L 9) = 14 ∧
    (((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 14) ∨
  ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 14) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 14) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 15) ∨
  ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 15) ∨
  ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 15) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 15) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 16) ∨
  ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 16))) ∨
  ((columnSum d L 10) = 14 ∧ (Q (columnSum d L) L 9) = 14 ∧
    (((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 9))) ∨
  ((columnSum d L 10) = 14 ∧ (Q (columnSum d L) L 9) = 15 ∧
    (((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 1) ∨
  ((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 1) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 3) ∨
  ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 3) ∨
  ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 3) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 3) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 4) ∨
  ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 5))) ∨
  ((columnSum d L 10) = 15 ∧ (Q (columnSum d L) L 9) = 15 ∧
    (((columnSum d L 11) = 8 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 8) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 10) ∨
  ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 10) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 10) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 17 ∧ (Q (columnSum d L) L 10) = 13))) ∨
  ((columnSum d L 10) = 16 ∧ (Q (columnSum d L) L 9) = 15 ∧
    (((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 14) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 15) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 18) ∨
  ((columnSum d L 11) = 10 ∧ (Q (columnSum d L) L 10) = 18) ∨
  ((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 18))) ∨
  ((columnSum d L 10) = 16 ∧ (Q (columnSum d L) L 9) = 16 ∧
    (((columnSum d L 11) = 11 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 12 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 13 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 14 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 15 ∧ (Q (columnSum d L) L 10) = 0) ∨
  ((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 0))) ∨
  ((columnSum d L 10) = 17 ∧ (Q (columnSum d L) L 9) = 16 ∧
    (((columnSum d L 11) = 16 ∧ (Q (columnSum d L) L 10) = 9) ∨
  ((columnSum d L 11) = 17 ∧ (Q (columnSum d L) L 10) = 9))) ∨
  ((columnSum d L 10) = 18 ∧ (Q (columnSum d L) L 9) = 16 ∧
    (((columnSum d L 11) = 1 ∧ (Q (columnSum d L) L 10) = 11) ∨
  ((columnSum d L 11) = 2 ∧ (Q (columnSum d L) L 10) = 11) ∨
  ((columnSum d L 11) = 3 ∧ (Q (columnSum d L) L 10) = 11) ∨
  ((columnSum d L 11) = 4 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 5 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 12) ∨
  ((columnSum d L 11) = 6 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 7 ∧ (Q (columnSum d L) L 10) = 13) ∨
  ((columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 12)))) ∧
    (Q (columnSum d L) L 9 = 16 → Q (columnSum d L) L 10 ≠ 8) ∧
    (columnSum d L 10 = 17 → Q (columnSum d L) L 10 = 9) ∧
    (columnSum d L 10 = 17 → columnSum d L 11 ≤ 17) ∧
    (columnSum d L 10 = 18 → Q (columnSum d L) L 10 ≠ 14) ∧
    ((((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 10) → (carry (columnSum d L) (L - 11)) = 0 ∧ (carry (T (columnSum d L) L) (L - 11)) = 0 ∧ (carry (R (columnSum d L) L) (L - 11)) = 1) ∧
  (((columnSum d L 10) = 9 ∧ (Q (columnSum d L) L 9) = 11) → (carry (columnSum d L) (L - 11)) = 0 ∧ (carry (T (columnSum d L) L) (L - 11)) = 1 ∧ (carry (R (columnSum d L) L) (L - 11)) = 0) ∧
  (((columnSum d L 10) = 11 ∧ (Q (columnSum d L) L 9) = 14) → (carry (columnSum d L) (L - 11)) = 1 ∧ (carry (T (columnSum d L) L) (L - 11)) = 0 ∧ (carry (R (columnSum d L) L) (L - 11)) = 1) ∧
  (((columnSum d L 10) = 14 ∧ (Q (columnSum d L) L 9) = 14) →
    (columnSum d L 11) = 9 ∧ (Q (columnSum d L) L 10) = 9 ∧ (carry (columnSum d L) (L - 11)) = 0 ∧ (carry (T (columnSum d L) L) (L - 11)) = 0 ∧ (carry (R (columnSum d L) L) (L - 11)) = 1 ∧
    (carry (columnSum d L) (L - 12)) = 0 ∧ (carry (T (columnSum d L) L) (L - 12)) = 0 ∧ (carry (R (columnSum d L) L) (L - 12)) = 1 ∧ (Q (columnSum d L) L 11) = 9 ∧ (carry (Q (columnSum d L) L) (L - 10)) = (carry (Q (columnSum d L) L) (L - 11))) ∧
  (((columnSum d L 10) = 18 ∧ (Q (columnSum d L) L 10) = 14) →
    (columnSum d L 11) = 9 ∧ (carry (columnSum d L) (L - 11)) = 1 ∧ (carry (T (columnSum d L) L) (L - 11)) = 0 ∧ (carry (R (columnSum d L) L) (L - 11)) = 0 ∧
    (carry (columnSum d L) (L - 12)) = 1 ∧ (carry (T (columnSum d L) L) (L - 12)) = 0 ∧ (carry (R (columnSum d L) L) (L - 12)) = 1 ∧ (Q (columnSum d L) L 11) = 4 ∧ (carry (Q (columnSum d L) L) (L - 11)) = 0)) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 2 ∨ columnSum a V 9 = 11) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 8 ∧
      1 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 12 ∧
      carry (columnSum a V) 9 = (columnSum a V 8 + 1) / 10 ∧
      carry (columnSum p W) 9 = 0 ∧ carry (columnSum p W) 10 = 0 ∧
      columnSum d L 10 = columnSum p W 10 % 10 + 8 +
        carry (columnSum p W) (W - 10) ∧
      carry (columnSum p W) (W - 10) =
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) / 10 ∧
      carry (columnSum a V) 10 = columnSum a V 9 / 10 ∧
      carry (columnSum p W) 11 = columnSum p W 10 / 10 ∧
      columnSum d L 11 = (columnSum p W 11 + carry (columnSum p W) 11) % 10 +
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) % 10 ∧
      carry (columnSum p W) (W - 11) =
        (columnSum p W 11 + carry (columnSum p W) (W - 12)) / 10) := by
  exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_three
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#check @P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_three
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_three
