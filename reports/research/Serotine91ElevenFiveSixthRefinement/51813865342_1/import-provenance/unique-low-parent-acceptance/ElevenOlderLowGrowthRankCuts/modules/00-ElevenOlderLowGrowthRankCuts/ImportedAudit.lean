import P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.rankTree SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.cutRoots :=
  P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.numeric_after_six_no_cut_prefix n t hn ht d L hd hL

example
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L) :
    ¬ wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.cutRoots :=
  P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.actual196_no_cut_prefix t d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.numeric_after_six_no_cut_prefix
#print axioms P196.Direct196Nongrowth.ElevenOlderLowGrowthRankCuts.actual196_no_cut_prefix
