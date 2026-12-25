import P196.Direct196Nongrowth.ElevenOlderSixRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    [[4,11,17,15,11],[4,11,17,17,16],[4,14,2,18,11],[4,11,15,10,14],[4,11,17,15,14],[4,14,0,11,4]].all (fun p => (SevenColumn.prefixPredecessors p).all
      (fun w => match lookup P196.Direct196Nongrowth.EarlierFiveAncestryCuts.rankTree w with
        | none => false
        | some r => decide (r ≤ 1))) = true :=
  P196.Direct196Nongrowth.ElevenOlderSixRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ [[4,11,17,15,11],[4,11,17,17,16],[4,14,2,18,11],[4,11,15,10,14],[4,11,17,15,14],[4,14,0,11,4]] :=
  P196.Direct196Nongrowth.ElevenOlderSixRankCuts.numeric_after_three_no_cut_prefix n t hn ht d L hd hL

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ [[4,11,17,15,11],[4,11,17,17,16],[4,14,2,18,11],[4,11,15,10,14],[4,11,17,15,14],[4,14,0,11,4]] :=
  P196.Direct196Nongrowth.ElevenOlderSixRankCuts.actual196_no_cut_prefix t d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenOlderSixRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenOlderSixRankCuts.numeric_after_three_no_cut_prefix
#print axioms P196.Direct196Nongrowth.ElevenOlderSixRankCuts.actual196_no_cut_prefix
