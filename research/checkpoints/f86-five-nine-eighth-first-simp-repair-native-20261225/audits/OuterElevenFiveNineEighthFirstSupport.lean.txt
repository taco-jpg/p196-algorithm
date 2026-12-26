import P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport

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
    (hFifth : columnSum d L 4 = 5)
    (hSixth : columnSum d L 5 = 9) :
    8 ≤ L ∧
    (columnSum d L 6 = 4 →
      Q (columnSum d L) L 5 = 16 ∧ Q (columnSum d L) L 6 = 2 ∧
      T (columnSum d L) L 6 = 9 ∧ R (columnSum d L) L 6 = 0 ∧
      carry (columnSum d L) (L - 7) = 1 ∧
      carry (T (columnSum d L) L) (L - 7) = 1 ∧
      carry (R (columnSum d L) L) (L - 7) = 1 ∧
      nextColumns (Q (columnSum d L) L) L 6 = 9 ∧
      ((columnSum d L 7 = 17 ∧
        (Q (columnSum d L) L 7 = 2 ∨ Q (columnSum d L) L 7 = 3 ∨
         Q (columnSum d L) L 7 = 4 ∨ Q (columnSum d L) L 7 = 9)) ∨
       (columnSum d L 7 = 18 ∧
        (Q (columnSum d L) L 7 = 7 ∨ Q (columnSum d L) L 7 = 8 ∨
         Q (columnSum d L) L 7 = 9 ∨ Q (columnSum d L) L 7 = 11 ∨
         Q (columnSum d L) L 7 = 12 ∨ Q (columnSum d L) L 7 = 13)))) :=
  P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport.actual196_0001000_eleven_five_nine_eighth_first_support
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthFirstSupport.actual196_0001000_eleven_five_nine_eighth_first_support
