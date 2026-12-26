import P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option pp.universes false
set_option pp.explicit false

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
      17 ≤ L ∧
      ((columnSum d L 7 = 4 ∧ columnSum d L 8 = 9 ∧
          ((Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧ Q (columnSum d L) L 8 = 9) ∨
           (Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 6 ∧ (columnSum d L 8 = 4 ∨ columnSum d L 8 = 5 ∨ columnSum d L 8 = 6 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13)) ∨
        (columnSum d L 7 = 7 ∧ (columnSum d L 8 = 6 ∨ columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11)) ∨
        (columnSum d L 7 = 8 ∧ (columnSum d L 8 = 7 ∨ columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13 ∨ columnSum d L 8 = 14)) ∨
        (columnSum d L 7 = 9 ∧
          ((columnSum d L 8 = 7 ∧ Q (columnSum d L) L 6 = 10 ∧ Q (columnSum d L) L 7 = 15 ∧ Q (columnSum d L) L 8 = 9) ∨
           ((columnSum d L 8 = 9 ∨ columnSum d L 8 = 14) ∧ Q (columnSum d L) L 6 = 14 ∧ Q (columnSum d L) L 7 = 0 ∧ Q (columnSum d L) L 8 = 0))) ∨
        (columnSum d L 7 = 10 ∧ (columnSum d L 8 = 8 ∨ columnSum d L 8 = 9 ∨ columnSum d L 8 = 17)) ∨
        (columnSum d L 7 = 11 ∧ (columnSum d L 8 = 10 ∨ columnSum d L 8 = 11 ∨ columnSum d L 8 = 12 ∨ columnSum d L 8 = 13))) := by
  exact P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport.actual196_0001000_ten_eighth_thirty_one_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#check P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport.actual196_0001000_ten_eighth_thirty_one_support
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEighthThirtyOneSupport.actual196_0001000_ten_eighth_thirty_one_support
