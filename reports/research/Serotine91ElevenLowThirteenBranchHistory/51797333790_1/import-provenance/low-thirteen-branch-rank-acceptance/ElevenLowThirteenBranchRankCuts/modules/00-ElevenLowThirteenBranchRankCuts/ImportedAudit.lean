import P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    ([[1,12,8,0,12],[1,13,12,17,16],[1,18,9,16,11],[1,18,9,16,12],[7,18,12,8,4],[7,18,16,18,4]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all (fun _ => false)) = true ∧
    ([[3,4,17,1,4],[3,7,6,16,13],[3,17,0,14,4],[3,17,0,14,6],[15,17,5,17,9],[15,17,14,17,9]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,12,8,0,12],[1,13,12,17,16],[1,18,9,16,11],[1,18,9,16,12],[7,18,12,8,4],[7,18,16,18,4]] : List Word)) || P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.knownRankAtMost 0 w)) = true ∧
    ([[6,9,14,3,7],[6,9,14,3,8],[7,14,2,8,9],[7,14,2,8,14]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,12,8,0,12],[1,13,12,17,16],[1,18,9,16,11],[1,18,9,16,12],[7,18,12,8,4],[7,18,16,18,4],[3,4,17,1,4],[3,7,6,16,13],[3,17,0,14,4],[3,17,0,14,6],[15,17,5,17,9],[15,17,14,17,9]] : List Word)) || P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.knownRankAtMost 1 w)) = true ∧
    ([[15,8,5,17,9]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,12,8,0,12],[1,13,12,17,16],[1,18,9,16,11],[1,18,9,16,12],[7,18,12,8,4],[7,18,16,18,4],[3,4,17,1,4],[3,7,6,16,13],[3,17,0,14,4],[3,17,0,14,6],[15,17,5,17,9],[15,17,14,17,9],[6,9,14,3,7],[6,9,14,3,8],[7,14,2,8,9],[7,14,2,8,14]] : List Word)) || P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.knownRankAtMost 2 w)) = true :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ ([[6,9,14,3,8],[6,9,14,3,7],[3,7,6,16,13],[15,8,5,17,9],[15,17,5,17,9],[15,17,14,17,9]] : List Word) :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.numeric_after_four_no_cut_prefix n t hn ht d L hd hL

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ ([[6,9,14,3,8],[6,9,14,3,7],[3,7,6,16,13],[15,8,5,17,9],[15,17,5,17,9],[15,17,14,17,9]] : List Word) :=
  P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.actual196_no_cut_prefix t d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.numeric_after_four_no_cut_prefix
#print axioms P196.Direct196Nongrowth.ElevenLowThirteenBranchRankCuts.actual196_no_cut_prefix
