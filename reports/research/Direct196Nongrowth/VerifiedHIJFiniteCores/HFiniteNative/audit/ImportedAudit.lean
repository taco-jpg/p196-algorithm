import P196.Direct196Nongrowth.HFiveFiniteRankCertificate

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.HFiveFiniteRankCertificate

set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := checked_fast_rows

example : CheckedRows rankTree SevenColumn.prefixPredecessors := checked_rows

example : rankTree.All (fun w _r => w.length = 5 ∧
      P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) := checked_widths

example : finiteHRoots.all (checkInitial rankTree 7) = true := checked_initials

example : lookup rankTree [3,4,1,2,4] = some 7 ∧
      lookup rankTree [15,11,0,4,5] = some 3 ∧
      lookup rankTree [15,11,0,4,14] = some 3 ∧
      lookup rankTree [15,11,0,13,5] = some 3 ∧
      lookup rankTree [15,11,0,13,14] = some 3 := lookup_five_roots

example
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ finiteHRoots) :=
  numeric_after_eight_no_five_h_roots n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.checked_fast_rows
#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.checked_rows
#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.checked_widths
#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.checked_initials
#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.lookup_five_roots
#print axioms P196.Direct196Nongrowth.HFiveFiniteRankCertificate.numeric_after_eight_no_five_h_roots
