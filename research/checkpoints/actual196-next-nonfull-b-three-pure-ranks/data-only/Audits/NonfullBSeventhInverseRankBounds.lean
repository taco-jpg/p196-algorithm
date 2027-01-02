import P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds

set_option autoImplicit false

example (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 7) n [10,12,18,2,7,6,0] q) : n≤0 :=
  two_seven_six_zero_paths_bound n q path

example (n a : Nat) (q : List Nat) (range : 7≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [10,12,18,2,7,15,a] q) : n≤7 :=
  two_seven_fifteen_large_seventh_paths_bound n a q range path

#check P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_six_zero_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_six_zero_paths_bound
#check P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_fifteen_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSeventhInverseRankBounds.two_seven_fifteen_large_seventh_paths_bound
