import P196.Direct196Nongrowth.FSixteenHighTailRankCertificate

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.FSixteenHighTailRankCertificate

set_option autoImplicit false
set_option Elab.async false

example :
    CheckedRows rankTree SevenColumn.fastPrefixPredecessors :=
  checked_fast_rows

example :
    CheckedRows rankTree SevenColumn.prefixPredecessors :=
  checked_rows

example :
    rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths

example :
    highTailRoots.all (checkInitial rankTree 9) = true :=
  checked_initials

example :
    lookup rankTree [12,16,4,9,18] = some 0 :=
  lookup_tail_eighteen

example :
    lookup rankTree [12,16,4,9,14] = some 9 :=
  lookup_tail_fourteen

example :
    lookup rankTree [12,16,4,9,16] = some 9 :=
  lookup_tail_sixteen

example (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ highTailRoots) :=
  numeric_after_ten_no_high_tail n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.checked_fast_rows
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.checked_initials
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.lookup_tail_eighteen
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.lookup_tail_fourteen
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.lookup_tail_sixteen
#print axioms P196.Direct196Nongrowth.FSixteenHighTailRankCertificate.numeric_after_ten_no_high_tail
