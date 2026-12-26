import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary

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
    columnSum d L 4 ≤ 8 ∨
      (columnSum d L 4 = 9 ∧ 8 ≤ L ∧ columnSum d L 6 ≤ 9 ∧
        ((columnSum d L 5 = 8 ∧ columnSum d L 6 = 3 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) = 0 ∧
          carry (R (columnSum d L) L) (L - 6) = 1 ∧
          carry (Q (columnSum d L) L) (L - 6) = 1 ∧
          Q (columnSum d L) L 3 = 9 ∧ Q (columnSum d L) L 4 = 9 ∧
          Q (columnSum d L) L 5 = 9 ∧ 9 ≤ Q (columnSum d L) L 6) ∨
         (columnSum d L 5 = 9 ∧
          carry (columnSum d L) (L - 6) = 0 ∧
          carry (T (columnSum d L) L) (L - 6) =
            carry (R (columnSum d L) L) (L - 6) ∧
          ((Q (columnSum d L) L 3 = 7 ∧
            Q (columnSum d L) L 4 = 17 ∧ Q (columnSum d L) L 5 = 17) ∨
           (Q (columnSum d L) L 3 = 9 ∧
            Q (columnSum d L) L 4 = 9 ∧ Q (columnSum d L) L 5 = 9))))) :=
  P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenNinthCarryBoundary.actual196_0001000_ten_ninth_carry_boundary
