import P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds

open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example
    (n a : Nat) (q : List Nat)
    (range : 11≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,2,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound n a q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.two_large_seventh_paths_bound

example
    (n a : Nat) (q : List Nat)
    (range : 12≤a ∧ a≤18)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,3,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound n a q range path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.three_large_seventh_paths_bound

example
    (n : Nat) (q : List Nat)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,4,0] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound n q path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.four_zero_seventh_paths_bound

example
    (n a : Nat) (q : List Nat)
    (small : a≤5)
    (path : BackPath (LongEdge 7) n [1,6,9,11,9,9,a] q) : n≤0 :=
  @P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound n a q small path

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthTerminalSeventhRankBounds.nine_small_seventh_paths_bound

