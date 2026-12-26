import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen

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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
      11 ≤ columnSum d L 10 ∧ carry (columnSum d L) (L - 10) = 1 ∧
      Q (columnSum d L) L 6 = 10 ∧
      1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4 := by
  exact P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree

#check P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
