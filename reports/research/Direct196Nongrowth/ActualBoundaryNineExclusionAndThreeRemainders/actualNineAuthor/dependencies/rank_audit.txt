import P196.Direct196Nongrowth.BoundaryNineRankReuse

set_option autoImplicit false
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth

example :
    BoundaryNineRankReuse.nineParents.all
      (fun p => decide (lookup NeighborFiveRankCertificate.rankTree p = some 2)) = true := by
  exact BoundaryNineRankReuse.five_nine_parent_lookups

example (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ BoundaryNineRankReuse.nineParents) := by
  exact BoundaryNineRankReuse.numeric_after_three_no_nine_parent n t hn ht d L hd hL

#print axioms P196.Direct196Nongrowth.BoundaryNineRankReuse.five_nine_parent_lookups
#print axioms P196.Direct196Nongrowth.BoundaryNineRankReuse.numeric_after_three_no_nine_parent
