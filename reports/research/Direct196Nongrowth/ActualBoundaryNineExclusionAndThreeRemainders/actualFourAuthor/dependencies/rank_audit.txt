import P196.Direct196Nongrowth.BoundaryFourRankReuse

set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate

example (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈
      P196.Direct196Nongrowth.BoundaryFourRankReuse.fourParents) := by
  exact P196.Direct196Nongrowth.BoundaryFourRankReuse.numeric_after_three_no_four_parent
    n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.BoundaryFourRankReuse.numeric_after_three_no_four_parent
