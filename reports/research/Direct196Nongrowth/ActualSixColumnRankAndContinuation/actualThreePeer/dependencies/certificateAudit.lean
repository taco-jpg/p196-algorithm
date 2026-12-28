import P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate
set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : rankTree.All (fun w _r =>
    w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths
example : excludedI.all (checkInitial rankTree 5) = true := checked_initials
example (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    wordPrefix (columnSum d L) 5 ≠ [13,7,8,11,18] :=
  numeric_after_six_ne_second_I n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate.checked_initials
#print axioms P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate.numeric_after_six_ne_second_I
