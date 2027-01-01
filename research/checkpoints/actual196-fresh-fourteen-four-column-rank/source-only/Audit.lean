import P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

namespace P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBoundsAudit

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds

example
    (n a : Nat) (q : List Nat)
    (aBound : a<19) (nonNine : a≠9)
    (path : BackPath (LongEdge 4) n [14,3,2,a] q) : n≤3 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_two_fourth_paths_bound

example
    (n a : Nat) (q : List Nat)
    (aBound : a<19) (large : 7≤a)
    (path : BackPath (LongEdge 4) n [14,3,11,a] q) : n≤6 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_eleven_fourth_paths_bound

example
    (t W a : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,2,a]) : a=9 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_two_fourth_nine

example
    (t W a : Nat) (d : Nat → Nat)
    (room : 4≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,11,a]) : a≤6 :=
  @P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_eleven_fourth_small

end P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBoundsAudit

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_two_fourth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.fourteen_three_eleven_fourth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_two_fourth_nine
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenFourColumnRankBounds.actual_fourteen_three_eleven_fourth_small
