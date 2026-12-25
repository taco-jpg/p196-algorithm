import P196.Direct196Nongrowth.NeighborSixImmediateCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumn.Certificate

example : CheckedRows (RankTree.node 72651212 [10,6,9,1,17,0] 0
  (RankTree.node 59848763 [5,3,4,11,0,17] 0
  (RankTree.node 59848762 [5,3,4,11,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72651302 [10,6,9,2,2,14] 1
  (RankTree.node 72651301 [10,6,9,2,2,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)) SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.NeighborSixImmediateCuts.checked_rows

example :
    lookup (RankTree.node 72651212 [10,6,9,1,17,0] 0
  (RankTree.node 59848763 [5,3,4,11,0,17] 0
  (RankTree.node 59848762 [5,3,4,11,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72651302 [10,6,9,2,2,14] 1
  (RankTree.node 72651301 [10,6,9,2,2,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)) [10,6,9,1,17,0] = some 0 ∧
    lookup (RankTree.node 72651212 [10,6,9,1,17,0] 0
  (RankTree.node 59848763 [5,3,4,11,0,17] 0
  (RankTree.node 59848762 [5,3,4,11,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72651302 [10,6,9,2,2,14] 1
  (RankTree.node 72651301 [10,6,9,2,2,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)) [10,6,9,2,2,13] = some 1 ∧
    lookup (RankTree.node 72651212 [10,6,9,1,17,0] 0
  (RankTree.node 59848763 [5,3,4,11,0,17] 0
  (RankTree.node 59848762 [5,3,4,11,0,16] 0
  RankTree.empty
  RankTree.empty)
  RankTree.empty)
  (RankTree.node 72651302 [10,6,9,2,2,14] 1
  (RankTree.node 72651301 [10,6,9,2,2,13] 1
  RankTree.empty
  RankTree.empty)
  RankTree.empty)) [10,6,9,2,2,14] = some 1 :=
  P196.Direct196Nongrowth.NeighborSixImmediateCuts.initial_ranks

example : ∀ (n t : Nat), 0 < n → 2 ≤ t →
    ∀ (d : Nat → Nat) (L : Nat), Canonical (orbit n t) d L → 6 ≤ L →
    ¬ ([columnSum d L 0,columnSum d L 1,columnSum d L 2,
         columnSum d L 3,columnSum d L 4,columnSum d L 5] = [10,6,9,1,17,0] ∨
       [columnSum d L 0,columnSum d L 1,columnSum d L 2,
         columnSum d L 3,columnSum d L 4,columnSum d L 5] = [10,6,9,2,2,13] ∨
       [columnSum d L 0,columnSum d L 1,columnSum d L 2,
         columnSum d L 3,columnSum d L 4,columnSum d L 5] = [10,6,9,2,2,14]) :=
  P196.Direct196Nongrowth.NeighborSixImmediateCuts.numeric_after_two_no_cut_prefix

#print axioms P196.Direct196Nongrowth.NeighborSixImmediateCuts.checked_rows
#print axioms P196.Direct196Nongrowth.NeighborSixImmediateCuts.initial_ranks
#print axioms P196.Direct196Nongrowth.NeighborSixImmediateCuts.numeric_after_two_no_cut_prefix
