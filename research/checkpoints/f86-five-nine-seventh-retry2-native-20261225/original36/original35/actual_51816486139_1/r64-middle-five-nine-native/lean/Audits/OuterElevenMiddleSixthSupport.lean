import P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport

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
    (hUthree : columnSum d L 3 = 11)
    (hFifthLower : 5 ≤ columnSum d L 4)
    (hFifthUpper : columnSum d L 4 ≤ 8) :
    6 ≤ L ∧
    carry (columnSum d L) 5 = 0 ∧
    carry (T (columnSum d L) L) 5 = 1 ∧
    T (columnSum d L) L 3 = 3 ∧ R (columnSum d L) L 3 = 8 ∧
    (((columnSum d L 4) = 5 ∧ (Q (columnSum d L) L 3) = 16 ∧
    (((Q (columnSum d L) L 4) = 7 ∧ 7 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 9) ∨
     ((Q (columnSum d L) L 4) = 8 ∧ 10 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 11))) ∨
  ((columnSum d L 4) = 6 ∧ (Q (columnSum d L) L 3) = 16 ∧
    (((Q (columnSum d L) L 4) = 16 ∧ ((9 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 12) ∨ (columnSum d L 5) = 14)) ∨
     ((Q (columnSum d L) L 4) = 17 ∧ 12 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 14) ∨
     ((Q (columnSum d L) L 4) = 18 ∧ ((columnSum d L 5) = 9 ∨ (14 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 16))))) ∨
  ((columnSum d L 4) = 7 ∧ (Q (columnSum d L) L 3) = 17 ∧
    (((Q (columnSum d L) L 4) = 1 ∧ 2 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 4) ∨
     ((Q (columnSum d L) L 4) = 2 ∧ 4 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 7) ∨
     ((Q (columnSum d L) L 4) = 3 ∧ 7 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 9) ∨
     ((Q (columnSum d L) L 4) = 6 ∧ 15 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 17) ∨
     ((Q (columnSum d L) L 4) = 7 ∧ 17 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 18))) ∨
  ((columnSum d L 4) = 8 ∧ (Q (columnSum d L) L 3) = 17 ∧
    (((Q (columnSum d L) L 4) = 8 ∧ (columnSum d L 5) ≤ 1) ∨
     ((Q (columnSum d L) L 4) = 10 ∧ 5 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 7) ∨
     ((Q (columnSum d L) L 4) = 11 ∧ 7 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 9) ∨
     ((Q (columnSum d L) L 4) = 12 ∧ 10 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 11) ∨
     ((Q (columnSum d L) L 4) = 15 ∧ 17 ≤ (columnSum d L 5) ∧ (columnSum d L 5) ≤ 18)))) :=
  P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport.actual196_0001000_eleven_middle_sixth_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hFifthLower hFifthUpper

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport.actual196_0001000_eleven_middle_sixth_support
