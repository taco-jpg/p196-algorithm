import P196.Direct196Nongrowth.FourEarlierIExclusionCertificate
set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.FourEarlierIExclusionCertificate

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows
example : rankTree.All (fun w _r =>
    w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths
example : excludedI.all (checkInitial rankTree 3) = true := checked_initials
example (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ excludedI) :=
  numeric_after_four_no_excluded_I n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.checked_initials
#print axioms P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.numeric_after_four_no_excluded_I
