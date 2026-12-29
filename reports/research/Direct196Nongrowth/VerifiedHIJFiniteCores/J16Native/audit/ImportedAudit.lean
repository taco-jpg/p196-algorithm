import P196.Direct196Nongrowth.JSixteenFiniteRankCertificate

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.JSixteenFiniteRankCertificate

set_option autoImplicit false

example : CheckedRows rankTree SevenColumn.fastPrefixPredecessors :=
  checked_fast_rows

example : CheckedRows rankTree SevenColumn.prefixPredecessors :=
  checked_rows

example : rankTree.All (fun w _r => w.length = 5 ∧
    P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true) :=
  checked_widths

example : finiteJRoots.all (checkInitial rankTree 4) = true :=
  checked_initials

example :
    lookup rankTree [3,17,16,12,10] = some 1 ∧
      lookup rankTree [16,8,6,0,2] = some 2 ∧
      lookup rankTree [16,8,6,0,11] = some 4 ∧
      lookup rankTree [16,8,15,0,2] = some 1 ∧
      lookup rankTree [16,8,15,0,11] = some 4 ∧
      lookup rankTree [16,8,15,9,11] = some 4 ∧
      lookup rankTree [16,17,6,0,2] = some 0 ∧
      lookup rankTree [16,17,6,0,11] = some 0 ∧
      lookup rankTree [3,17,16,12,13] = some 1 ∧
      lookup rankTree [16,8,6,0,7] = some 4 ∧
      lookup rankTree [16,8,6,0,16] = some 4 ∧
      lookup rankTree [16,8,15,0,7] = some 4 ∧
      lookup rankTree [16,8,15,0,16] = some 4 ∧
      lookup rankTree [16,8,15,9,16] = some 4 ∧
      lookup rankTree [16,17,6,0,7] = some 0 ∧
      lookup rankTree [16,17,6,0,16] = some 0 :=
  lookup_sixteen_roots

example
    (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ finiteJRoots) := by
  exact numeric_after_five_no_sixteen_j_roots n t hn ht d L hd hL

#print axioms checked_fast_rows
#print axioms checked_rows
#print axioms checked_widths
#print axioms checked_initials
#print axioms lookup_sixteen_roots
#print axioms numeric_after_five_no_sixteen_j_roots
