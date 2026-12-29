import P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 2) (h1 : columnSum d W 1 = 13) :
    columnSum d W 2 ≤ 11 := by
  exact P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_two_thirteen_third_le_eleven k W d hcanon hW h0 h1

#check @P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_two_thirteen_third_le_eleven
#print axioms P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_two_thirteen_third_le_eleven

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W) (hW : 5 ≤ W)
    (h0 : columnSum d W 0 = 5) (h1 : columnSum d W 1 = 7) :
    columnSum d W 2 ≤ 12 := by
  exact P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_five_seven_third_le_twelve k W d hcanon hW h0 h1

#check @P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_five_seven_third_le_twelve
#print axioms P196.Actual196NongrowthAdjacency.TwoThirteenFiveSevenThirdBounds.actual196_five_seven_third_le_twelve
