import P196.Direct196Nongrowth.FocusedTenSixForkCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    P196.Direct196Nongrowth.FocusedTenSixForkCuts.newRankTree.All (fun p r => P196.Direct196Nongrowth.FocusedTenSixForkCuts.checkNewRow p r = true) :=
  P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_new_rows

example :
    P196.Direct196Nongrowth.FocusedTenSixForkCuts.newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) :=
  P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_new_widths

example (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 6 ≤ L →
      P196.Direct196Nongrowth.FocusedTenSixForkCuts.mixedLookup ([columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5]) = some r →
      t ≤ r :=
  P196.Direct196Nongrowth.FocusedTenSixForkCuts.numeric_time_le_rank n hn t

example :
    ([([18,7,4,5,11,9],0,[[9,3,12,2,5,9],[9,3,12,2,5,14]]),([9,3,12,2,5,9],0,[[4,11,15,10,12,9]]),([4,11,15,10,12,9],1,[[13,7,8,2,9,9]]),([9,3,12,2,5,14],0,[[4,11,15,10,12,6]]),([4,11,15,10,12,6],1,[[13,7,8,2,9,16]]),([18,16,13,5,2,0],0,[[9,8,6,12,10,9]]),([9,8,6,12,10,9],0,[[4,14,2,16,4,9],[4,14,2,16,4,14]]),([4,14,2,16,4,9],0,[[2,7,1,8,2,4]]),([2,7,1,8,2,4],0,[[1,3,10,13,10,11]]),([1,3,10,13,10,11],1,[[10,2,8,5,5,6],[10,2,8,5,5,15],[10,11,8,5,5,6],[10,11,8,5,5,15],[10,11,8,5,14,6],[10,11,8,5,14,15]]),([4,14,2,16,4,14],0,[[2,7,1,8,2,7]]),([2,7,1,8,2,7],0,[[1,3,10,13,10,13]]),([1,3,10,13,10,13],1,[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,9],0,[[9,8,6,12,15,4],[9,8,6,12,15,9]]),([9,8,6,12,15,4],0,[[4,14,2,16,7,2]]),([4,14,2,16,7,2],0,[[2,7,1,8,3,11]]),([2,7,1,8,3,11],0,[[1,3,10,13,11,5]]),([1,3,10,13,11,5],1,[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([9,8,6,12,15,9],0,[[4,14,2,16,7,4]]),([4,14,2,16,7,4],0,[[2,7,1,8,3,12]]),([2,7,1,8,3,12],0,[[1,3,10,13,11,5]]),([18,7,4,5,2,18],0,[[9,3,12,2,1,9]]),([9,3,12,2,1,9],0,[[4,11,15,10,10,9]]),([4,11,15,10,10,9],1,[[13,7,8,2,8,1],[13,7,8,2,8,10]]),([18,16,13,5,2,9],0,[[9,8,6,12,10,14]]),([9,8,6,12,10,14],0,[[4,14,2,16,4,17]]),([4,14,2,16,4,17],0,[[2,7,1,8,2,8]]),([2,7,1,8,2,8],0,[[1,3,10,13,10,13]]),([18,16,13,5,11,18],0,[[9,8,6,12,15,8]]),([9,8,6,12,15,8],0,[[4,14,2,16,7,4]]),([18,7,4,5,11,10],0,[[9,3,12,2,5,15]]),([9,3,12,2,5,15],0,[[4,11,15,10,12,7]]),([4,11,15,10,12,7],1,[[13,7,8,2,9,17]]),([18,16,13,5,2,1],0,[[9,8,6,12,10,10]]),([9,8,6,12,10,10],0,[[4,14,2,16,4,15]]),([4,14,2,16,4,15],0,[[2,7,1,8,2,7]]),([18,16,13,5,2,10],0,[[9,8,6,12,10,14]]),([18,16,13,5,11,10],0,[[9,8,6,12,15,4]])] : List (Word × Nat × List Word)).all (fun item => decide (item.1.length = 6 ∧ item.1 ≠ item.1.reverse ∧
    ((item.2.1 = 0 ∧
      (10 < item.1[0]! ∨ item.2.2.all (fun w => decide (w[0]! ≤ 8)) = true)) ∨
     (item.2.1 = 1 ∧ item.2.2.all (fun w => decide (10 ≤ w[0]!)) = true)) ∧
    (SevenColumn.prefixPredecessors item.1).all (fun w =>
      decide (P196.Direct196Nongrowth.FocusedTenSixForkCuts.mixedAtMost 6 w = true ∨ w ∈ item.2.2)) = true)) = true :=
  P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_transition_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p : Word) (g : Nat) (options : List Word)
    (hp : (p,g,options) ∈ ([([18,7,4,5,11,9],0,[[9,3,12,2,5,9],[9,3,12,2,5,14]]),([9,3,12,2,5,9],0,[[4,11,15,10,12,9]]),([4,11,15,10,12,9],1,[[13,7,8,2,9,9]]),([9,3,12,2,5,14],0,[[4,11,15,10,12,6]]),([4,11,15,10,12,6],1,[[13,7,8,2,9,16]]),([18,16,13,5,2,0],0,[[9,8,6,12,10,9]]),([9,8,6,12,10,9],0,[[4,14,2,16,4,9],[4,14,2,16,4,14]]),([4,14,2,16,4,9],0,[[2,7,1,8,2,4]]),([2,7,1,8,2,4],0,[[1,3,10,13,10,11]]),([1,3,10,13,10,11],1,[[10,2,8,5,5,6],[10,2,8,5,5,15],[10,11,8,5,5,6],[10,11,8,5,5,15],[10,11,8,5,14,6],[10,11,8,5,14,15]]),([4,14,2,16,4,14],0,[[2,7,1,8,2,7]]),([2,7,1,8,2,7],0,[[1,3,10,13,10,13]]),([1,3,10,13,10,13],1,[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,9],0,[[9,8,6,12,15,4],[9,8,6,12,15,9]]),([9,8,6,12,15,4],0,[[4,14,2,16,7,2]]),([4,14,2,16,7,2],0,[[2,7,1,8,3,11]]),([2,7,1,8,3,11],0,[[1,3,10,13,11,5]]),([1,3,10,13,11,5],1,[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([9,8,6,12,15,9],0,[[4,14,2,16,7,4]]),([4,14,2,16,7,4],0,[[2,7,1,8,3,12]]),([2,7,1,8,3,12],0,[[1,3,10,13,11,5]]),([18,7,4,5,2,18],0,[[9,3,12,2,1,9]]),([9,3,12,2,1,9],0,[[4,11,15,10,10,9]]),([4,11,15,10,10,9],1,[[13,7,8,2,8,1],[13,7,8,2,8,10]]),([18,16,13,5,2,9],0,[[9,8,6,12,10,14]]),([9,8,6,12,10,14],0,[[4,14,2,16,4,17]]),([4,14,2,16,4,17],0,[[2,7,1,8,2,8]]),([2,7,1,8,2,8],0,[[1,3,10,13,10,13]]),([18,16,13,5,11,18],0,[[9,8,6,12,15,8]]),([9,8,6,12,15,8],0,[[4,14,2,16,7,4]]),([18,7,4,5,11,10],0,[[9,3,12,2,5,15]]),([9,3,12,2,5,15],0,[[4,11,15,10,12,7]]),([4,11,15,10,12,7],1,[[13,7,8,2,9,17]]),([18,16,13,5,2,1],0,[[9,8,6,12,10,10]]),([9,8,6,12,10,10],0,[[4,14,2,16,4,15]]),([4,14,2,16,4,15],0,[[2,7,1,8,2,7]]),([18,16,13,5,2,10],0,[[9,8,6,12,10,14]]),([18,16,13,5,11,10],0,[[9,8,6,12,15,4]])] : List (Word × Nat × List Word)))
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5] = p) :
    6 ≤ W ∧ [columnSum e W 0,columnSum e W 1,columnSum e W 2,columnSum e W 3,columnSum e W 4,columnSum e W 5] ∈ options ∧
      carry (columnSum e W) W = g ∧ L = W+g :=
  P196.Direct196Nongrowth.FocusedTenSixForkCuts.numeric_predecessor_after_eight n t hn ht e d W L he hd hL p g options hp hcurrent

#print axioms P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_new_rows
#print axioms P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_new_widths
#print axioms P196.Direct196Nongrowth.FocusedTenSixForkCuts.numeric_time_le_rank
#print axioms P196.Direct196Nongrowth.FocusedTenSixForkCuts.checked_transition_rows
#print axioms P196.Direct196Nongrowth.FocusedTenSixForkCuts.numeric_predecessor_after_eight
