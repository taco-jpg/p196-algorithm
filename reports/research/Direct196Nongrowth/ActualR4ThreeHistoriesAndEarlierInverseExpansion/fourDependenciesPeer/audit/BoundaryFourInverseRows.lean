import P196.Direct196Nongrowth.BoundaryFourInverseRows

set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth.BoundaryFourInverseRows

example : SevenColumn.prefixPredecessors [4,18,0,10,0] = [[2,9,0,5,0]] := by
  exact first_complete_row

example : SevenColumn.prefixPredecessors [4,18,5,0,5] = [[2,9,2,10,2]] := by
  exact second_complete_row

example (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ boundaryRoots) := by
  exact numeric_after_three_no_new_four_parent n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.BoundaryFourInverseRows.first_complete_row
#print axioms P196.Direct196Nongrowth.BoundaryFourInverseRows.second_complete_row
#print axioms P196.Direct196Nongrowth.BoundaryFourInverseRows.numeric_after_three_no_new_four_parent
