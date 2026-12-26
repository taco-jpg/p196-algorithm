import P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture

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
    7 ≤ L ∧
    Q (columnSum d L) L 3 = 16 ∧ Q (columnSum d L) L 4 = 7 ∧
    T (columnSum d L) L 5 = 18 ∧ R (columnSum d L) L 5 = 18 ∧
    carry (columnSum d L) (L - 6) = 0 ∧
    carry (T (columnSum d L) L) (L - 6) = 1 ∧
    ((Q (columnSum d L) L 5 = 16 ∧
      carry (R (columnSum d L) L) (L - 6) = 0 ∧
      4 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 7) ∨
     (Q (columnSum d L) L 5 = 17 ∧
      carry (R (columnSum d L) L) (L - 6) = 1 ∧
      7 ≤ columnSum d L 6 ∧ columnSum d L 6 ≤ 9)) :=
  P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture.actual196_0001000_eleven_five_nine_future
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree hFifth hSixth

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture.actual196_0001000_eleven_five_nine_future
