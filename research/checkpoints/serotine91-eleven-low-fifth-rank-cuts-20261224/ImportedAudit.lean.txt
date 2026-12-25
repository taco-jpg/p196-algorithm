import P196.Direct196Nongrowth.ElevenLowFifthRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    ([[1,1,16,12,0],[1,1,16,12,4],[1,12,8,1,9],[2,3,13,5,0]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all (fun _ => false)) = true ∧
    ([[2,3,13,5,1],[2,3,13,5,10],[3,4,17,3,9],[3,7,6,16,11],[3,7,6,18,16],[3,7,6,18,18],[4,7,6,11,0]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,1,16,12,0],[1,1,16,12,4],[1,12,8,1,9],[2,3,13,5,0]] : List Word)) || P196.Direct196Nongrowth.ElevenLowFifthRankCuts.knownRankAtMost 0 w)) = true ∧
    ([[4,7,6,11,2],[4,7,6,12,1],[6,9,14,3,3],[6,9,14,7,13],[6,9,14,7,17],[6,9,14,7,18],[6,14,13,13,2],[6,14,13,13,3],[6,14,13,17,12],[6,14,13,17,13],[6,14,13,17,17],[8,14,13,2,1],[8,14,13,2,2]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,1,16,12,0],[1,1,16,12,4],[1,12,8,1,9],[2,3,13,5,0],[2,3,13,5,1],[2,3,13,5,10],[3,4,17,3,9],[3,7,6,16,11],[3,7,6,18,16],[3,7,6,18,18],[4,7,6,11,0]] : List Word)) || P196.Direct196Nongrowth.ElevenLowFifthRankCuts.knownRankAtMost 1 w)) = true ∧
    ([[8,14,13,2,6],[8,14,13,4,4],[13,9,8,7,6],[13,9,8,7,7],[13,9,8,16,6],[13,9,8,16,7],[13,9,8,16,15],[13,9,8,16,16]] : List Word).all (fun p =>
      (SevenColumn.prefixPredecessors p).all 
        (fun w => decide (w ∈ ([[1,1,16,12,0],[1,1,16,12,4],[1,12,8,1,9],[2,3,13,5,0],[2,3,13,5,1],[2,3,13,5,10],[3,4,17,3,9],[3,7,6,16,11],[3,7,6,18,16],[3,7,6,18,18],[4,7,6,11,0],[4,7,6,11,2],[4,7,6,12,1],[6,9,14,3,3],[6,9,14,7,13],[6,9,14,7,17],[6,9,14,7,18],[6,14,13,13,2],[6,14,13,13,3],[6,14,13,17,12],[6,14,13,17,13],[6,14,13,17,17],[8,14,13,2,1],[8,14,13,2,2]] : List Word)) || P196.Direct196Nongrowth.ElevenLowFifthRankCuts.knownRankAtMost 2 w)) = true :=
  P196.Direct196Nongrowth.ElevenLowFifthRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ ([[13,9,8,7,7],[13,9,8,16,7],[13,9,8,16,16],[8,14,13,2,2],[8,14,13,2,6],[13,9,8,7,6],[13,9,8,16,6],[13,9,8,16,15],[8,14,13,2,1],[8,14,13,4,4]] : List Word) :=
  P196.Direct196Nongrowth.ElevenLowFifthRankCuts.numeric_after_four_no_cut_prefix n t hn ht d L hd hL

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ ([[13,9,8,7,7],[13,9,8,16,7],[13,9,8,16,16],[8,14,13,2,2],[8,14,13,2,6],[13,9,8,7,6],[13,9,8,16,6],[13,9,8,16,15],[8,14,13,2,1],[8,14,13,4,4]] : List Word) :=
  P196.Direct196Nongrowth.ElevenLowFifthRankCuts.actual196_no_cut_prefix t d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenLowFifthRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowFifthRankCuts.numeric_after_four_no_cut_prefix
#print axioms P196.Direct196Nongrowth.ElevenLowFifthRankCuts.actual196_no_cut_prefix
