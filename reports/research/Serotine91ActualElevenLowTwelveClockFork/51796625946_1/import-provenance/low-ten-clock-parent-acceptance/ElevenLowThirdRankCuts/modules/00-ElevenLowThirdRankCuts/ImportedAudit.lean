import P196.Direct196Nongrowth.ElevenLowThirdRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows P196.Direct196Nongrowth.ElevenLowThirdRankCuts.rankTree SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.ElevenLowThirdRankCuts.checked_rows

example
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) : ¬ wordPrefix (columnSum d L) 5 ∈ P196.Direct196Nongrowth.ElevenLowThirdRankCuts.cutRoots :=
  P196.Direct196Nongrowth.ElevenLowThirdRankCuts.numeric_after_twelve_no_cut_prefix n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.ElevenLowThirdRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.ElevenLowThirdRankCuts.numeric_after_twelve_no_cut_prefix
