import P196.Direct196Nongrowth.OElevenSavedRankCuts

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example :
    CheckedRows P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree SevenColumn.prefixPredecessors :=
  P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_rows

example :
    P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_widths

example :
    P196.Direct196Nongrowth.OElevenSavedRankCuts.cutRoots.all
      (checkInitial P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree 3) = true :=
  P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_initials

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ ([
  [10,0,2,0,8],
  [10,0,11,0,8],
  [10,0,11,0,17],
  [10,0,11,9,17],
  [10,9,11,0,17],
  [10,9,11,9,17],
  [10,0,11,0,9],
  [10,0,11,0,18],
  [10,0,11,9,18],
  [10,9,11,0,18],
  [10,9,11,9,18]
] : List Word)) :=
  P196.Direct196Nongrowth.OElevenSavedRankCuts.numeric_after_four_no_cut_prefix n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_rows
#print axioms P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_widths
#print axioms P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_initials
#print axioms P196.Direct196Nongrowth.OElevenSavedRankCuts.numeric_after_four_no_cut_prefix
