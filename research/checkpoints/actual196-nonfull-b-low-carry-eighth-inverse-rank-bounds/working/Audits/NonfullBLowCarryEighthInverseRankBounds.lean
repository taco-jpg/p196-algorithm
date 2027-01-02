import P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example
    (n a : Nat) (q : List Nat) (small : a≤2)
    (path : BackPath (LongEdge 8) n [10,12,18,2,7,15,3,a] q) : n≤2 :=
  @P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.third_small_eighth_paths_bound n a q small path

#check P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.third_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.third_small_eighth_paths_bound

example
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 8) n [10,12,18,2,7,15,5,0] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.fifth_zero_eighth_paths_bound n q path

#check P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.fifth_zero_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBLowCarryEighthInverseRankBounds.fifth_zero_eighth_paths_bound
