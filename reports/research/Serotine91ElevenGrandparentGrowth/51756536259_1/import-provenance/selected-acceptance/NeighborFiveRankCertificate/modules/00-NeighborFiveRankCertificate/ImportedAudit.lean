import P196.Direct196Nongrowth.NeighborFiveRankCertificate
open SevenColumn SevenColumn.Certificate
open P196.Direct196Nongrowth.NeighborFiveRankCertificate
set_option autoImplicit false

example : CheckedRows rankTree prefixPredecessors := checked_rows

example : [[1,7,15,10,1],[1,7,15,10,2],[1,7,15,10,3],[1,7,15,10,4],[1,7,15,10,5],[1,7,15,11,9],[1,7,15,11,10],[1,7,15,11,11]].all (checkInitial rankTree 5) = true := checked_initials

example : checkInitial rankTree 4 [1,7,15,10,1] = true := first_root_rank_four

example : rankTree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true) := checked_widths

#print axioms P196.Direct196Nongrowth.NeighborFiveRankCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.NeighborFiveRankCertificate.checked_initials
#print axioms P196.Direct196Nongrowth.NeighborFiveRankCertificate.first_root_rank_four
#print axioms P196.Direct196Nongrowth.NeighborFiveRankCertificate.checked_widths
