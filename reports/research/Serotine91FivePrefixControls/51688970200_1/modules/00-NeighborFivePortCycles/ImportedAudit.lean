import P196.Direct196Nongrowth.NeighborFivePortCycles
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false

example : BackPath (fun p q : Word => q ∈ prefixPredecessors p) 21 [1,7,15,10,9] [1,7,15,10,9] := P196.Direct196Nongrowth.NeighborFivePortCycles.cycle_path

example : ∀ p ∈ [[1,7,15,10,6],[1,7,15,10,7],[1,7,15,10,8],[1,7,15,10,9],[1,7,15,11,4],[1,7,15,11,5],[1,7,15,11,6],[1,7,15,11,7],[1,7,15,11,8]], ∃ n, n ≤ 21 ∧ BackPath (fun p q : Word => q ∈ prefixPredecessors p) n p [1,7,15,10,9] := P196.Direct196Nongrowth.NeighborFivePortCycles.checked_remaining_paths

example : ∀ (tree : RankTree) (_hrows : CheckedRows tree prefixPredecessors), ∀ p ∈ [[1,7,15,10,6],[1,7,15,10,7],[1,7,15,10,8],[1,7,15,10,9],[1,7,15,11,4],[1,7,15,11,5],[1,7,15,11,6],[1,7,15,11,7],[1,7,15,11,8]], lookup tree p = none := P196.Direct196Nongrowth.NeighborFivePortCycles.no_checked_rank_on_remaining

#print axioms P196.Direct196Nongrowth.NeighborFivePortCycles.cycle_path
#print axioms P196.Direct196Nongrowth.NeighborFivePortCycles.checked_remaining_paths
#print axioms P196.Direct196Nongrowth.NeighborFivePortCycles.no_checked_rank_on_remaining
