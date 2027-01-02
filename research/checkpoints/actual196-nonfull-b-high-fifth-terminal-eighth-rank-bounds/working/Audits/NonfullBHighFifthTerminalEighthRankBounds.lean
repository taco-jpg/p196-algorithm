import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example
    (n b : Nat) (q : List Nat)
    (small : b≤7)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,2,9,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.two_nine_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (small : b≤6)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,3,9,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.three_nine_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (small : b≤8)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,1,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound n b q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_one_small_eighth_paths_bound

example
    (n b : Nat) (q : List Nat)
    (range : 11≤b ∧ b≤18)
    (path : BackPath (LongEdge 8) n [1,6,9,11,9,4,2,b] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound n b q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalEighthRankBounds.four_two_large_eighth_paths_bound

