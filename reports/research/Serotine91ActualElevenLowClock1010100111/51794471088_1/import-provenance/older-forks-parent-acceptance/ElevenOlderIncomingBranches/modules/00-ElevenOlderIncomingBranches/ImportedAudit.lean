import P196.Direct196Nongrowth.ElevenOlderIncomingBranches

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    (SevenColumn.prefixPredecessors [2,5,17,14,15]).all (fun w : Word => decide (lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w = some 0)) = true ∧
    (SevenColumn.prefixPredecessors [4,11,15,10,11]).all
      (fun w => decide (w = [2,5,17,14,15] ∨ w ∈ ([[13,7,8,2,9],[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]] : List Word))) = true ∧
    ([[13,7,8,2,9],[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]] : List Word).all (fun w => decide (w.length = 5 ∧ w[0]! = 13)) = true ∧
    ([([4,14,2,16,6],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word)).all (fun item => decide
      (SevenColumn.prefixPredecessors item.1 = [item.2] ∧
      item.1.length = 5 ∧ item.2.length = 5 ∧
      item.2[0]! ≠ item.2[4]! ∧ (10 < item.1[0]! ∨ item.2[0]! ≤ 8))) = true :=
  P196.Direct196Nongrowth.ElevenOlderIncomingBranches.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hcurrent : wordPrefix (columnSum d L) 5 = [4,11,15,10,11]) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 ∈ ([[13,7,8,2,9],[13,7,8,2,18],[13,7,8,11,18],[13,7,17,2,9],[13,7,17,2,18],[13,7,17,11,18],[13,16,8,2,9],[13,16,8,2,18],[13,16,8,11,18],[13,16,17,2,9],[13,16,17,2,18],[13,16,17,11,18]] : List Word) ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.ElevenOlderIncomingBranches.numeric_after_three_growth n t hn ht e d W L he hd hL hcurrent

example
    (n t : Nat) (ht : 1 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (hp : (p,s) ∈ ([([4,14,2,16,6],[2,7,1,8,3]),([2,7,1,8,3],[1,3,10,13,11])] : List (Word × Word)))
    (hcurrent : wordPrefix (columnSum d L) 5 = p) :
    6 ≤ W ∧ wordPrefix (columnSum e W) 5 = s ∧
      carry (columnSum e W) W = 0 ∧ L = W :=
  P196.Direct196Nongrowth.ElevenOlderIncomingBranches.numeric_forced_nongrowth n t ht e d W L he hd hL p s hp hcurrent

#print axioms P196.Direct196Nongrowth.ElevenOlderIncomingBranches.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenOlderIncomingBranches.numeric_after_three_growth
#print axioms P196.Direct196Nongrowth.ElevenOlderIncomingBranches.numeric_forced_nongrowth
