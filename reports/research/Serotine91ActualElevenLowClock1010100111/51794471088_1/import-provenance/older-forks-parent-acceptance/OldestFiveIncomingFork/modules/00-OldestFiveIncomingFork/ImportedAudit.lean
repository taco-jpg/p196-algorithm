import P196.Direct196Nongrowth.OldestFiveIncomingFork

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    (SevenColumn.prefixPredecessors [1,3,10,13,11]).all
      (fun w => decide (w ∈ ([[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] : List Word))) = true ∧
    ([[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] : List Word).all (fun w => decide
      (w.length = 5 ∧ w[0]! = 10 ∧
      w[0]! ≠ w[4]! ∧ w[1]! ≠ w[4]! ∧
      w[2]! ≠ w[4]! ∧ w[3]! ≠ w[4]! ∧
      lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree w = none ∧
      lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = none ∧
      w ∉ ([[4,18,5,4,13],[4,18,5,4,15]] : List Word))) = true :=
  P196.Direct196Nongrowth.OldestFiveIncomingFork.checked_fork_rows

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,3,10,13,11]) :
    9 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,
      columnSum e W 3,columnSum e W 4] ∈ ([[10,2,8,5,6],[10,2,8,5,15],[10,2,8,14,6],[10,2,8,14,15],[10,2,17,5,6],[10,2,17,5,15],[10,2,17,14,6],[10,2,17,14,15],[10,11,8,5,6],[10,11,8,5,15],[10,11,8,14,6],[10,11,8,14,15],[10,11,17,5,6],[10,11,17,5,15],[10,11,17,14,6],[10,11,17,14,15]] : List Word) ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.OldestFiveIncomingFork.numeric_predecessor n t ht e d W L he hd hL hcurrent

#print axioms P196.Direct196Nongrowth.OldestFiveIncomingFork.checked_fork_rows
#print axioms P196.Direct196Nongrowth.OldestFiveIncomingFork.numeric_predecessor
