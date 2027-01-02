import P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds

open SevenColumn SevenColumn.Certificate

example
    (n a : Nat) (q : List Nat)
    (choice : a=16 ∨ a=17 ∨ a=18)
    (path : BackPath (LongEdge 6) n [10,12,18,2,7,a] q) : n≤2 :=
  P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound n a q choice path

example
    (n a : Nat) (q : List Nat)
    (choice : a≤8 ∨ a=10 ∨ a=11 ∨ a=12)
    (path : BackPath (LongEdge 6) n [10,12,18,11,16,a] q) : n≤3 :=
  P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound n a q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound
#check P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.two_seven_large_sixth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSixthInverseRankBounds.eleven_sixteen_small_sixth_paths_bound
