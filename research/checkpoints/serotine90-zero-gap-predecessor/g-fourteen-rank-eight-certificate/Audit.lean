import P196.Direct196Nongrowth.GFourteenRankEightCertificate

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.GFourteenRankEightCertificate
set_option autoImplicit false
set_option Elab.async false

example : CheckedRows rankTree SevenColumn.fastPrefixPredecessors :=
  checked_fast_rows
example : CheckedRows rankTree SevenColumn.prefixPredecessors :=
  checked_rows
example : rankTree.All (fun w _r => w.length = 5 ∧
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths
example : lookup rankTree [6,8,2,4,14] = some 8 :=
  lookup_g_fourteen
example (n t : Nat) (hn : 0 < n) (ht : 9 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [6,8,2,4,14] :=
  numeric_after_nine_no_g_fourteen n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.GFourteenRankEightCertificate.checked_fast_rows
#print axioms P196.Direct196Nongrowth.GFourteenRankEightCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.GFourteenRankEightCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.GFourteenRankEightCertificate.lookup_g_fourteen
#print axioms P196.Direct196Nongrowth.GFourteenRankEightCertificate.numeric_after_nine_no_g_fourteen
