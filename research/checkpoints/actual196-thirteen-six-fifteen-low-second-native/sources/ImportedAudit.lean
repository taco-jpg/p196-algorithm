import P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 3) (h1 : columnSum d W 1 = 8) :
    columnSum d W 2 ≤ 15 := by
  exact P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_three_eight_third_le_fifteen k W d hcanon hW h0 h1

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_three_eight_third_le_fifteen

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 6) (h1 : columnSum d W 1 = 17) :
    columnSum d W 2 ≤ 11 := by
  exact P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_six_seventeen_third_le_eleven k W d hcanon hW h0 h1

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_six_seventeen_third_le_eleven

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 13) (h1 : columnSum d W 1 = 15) :
    columnSum d W 2 ≤ 4 := by
  exact P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_fifteen_third_le_four k W d hcanon hW h0 h1

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_fifteen_third_le_four

example
    (k W : Nat) (d : Nat → Nat) (r s : Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (hr : r ≤ 1) (_hs : s ≤ 1)
    (h0 : columnSum d W 0 = 13)
    (h1 : columnSum d W 1 = 6+9*r)
    (h2 : columnSum d W 2 = 8+9*s) :
    r = 0 := by
  exact P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_six_fifteen_low_second k W d r s hcanon hW hr _hs h0 h1 h2

#print axioms P196.Actual196NongrowthAdjacency.ThirteenSixFifteenLowSecond.actual196_thirteen_six_fifteen_low_second
