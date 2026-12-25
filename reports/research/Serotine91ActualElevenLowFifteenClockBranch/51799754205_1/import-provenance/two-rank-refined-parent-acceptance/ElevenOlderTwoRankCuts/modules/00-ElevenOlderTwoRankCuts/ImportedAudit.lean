import P196.Direct196Nongrowth.ElevenOlderTwoRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.leafRoots.all (fun p =>
      (SevenColumn.prefixPredecessors p).all (fun _ => false)) = true ∧
    P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.middleRoots.all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun w => decide (w ∈ P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.leafRoots) || P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.knownRankAtMost 0 w)) = true ∧
    P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.cutRoots.all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun w => decide (w ∈ P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.middleRoots) || P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.knownRankAtMost 1 w)) = true :=
  P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.cutRoots :=
  P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.numeric_after_three_no_cut_prefix n t hn ht d L hd hL

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.cutRoots :=
  P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.actual196_no_cut_prefix t d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.numeric_after_three_no_cut_prefix
#print axioms P196.Direct196Nongrowth.ElevenOlderTwoRankCuts.actual196_no_cut_prefix
