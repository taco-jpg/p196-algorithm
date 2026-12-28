import P196.Direct196Nongrowth.NeighborFiveRankCertificate
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-!
SOURCE_ONLY_UNCOMPILED.
Five new boundary uses of the accepted Neighbor rank table. Only the five
lookups are reduced here; the old complete-row and width certificates are
reused unchanged. The actual-age conclusion concerns the supplied SAME
canonical row, with its explicit positive initial integer and time bound.
-/
namespace P196.Direct196Nongrowth.BoundaryNineRankReuse
open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

def nineParents : List Word :=
  [[4,18,0,10,3],[4,18,5,0,8],[4,18,5,4,18],
   [4,18,0,10,7],[4,18,5,0,3]]

theorem five_nine_parent_lookups :
    nineParents.all
      (fun p => decide (lookup NeighborFiveRankCertificate.rankTree p = some 2)) = true := by
  decide

theorem numeric_after_three_no_nine_parent
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) :
    ¬ (wordPrefix (columnSum d L) 5 ∈ nineParents) := by
  intro hbad
  have hr : lookup NeighborFiveRankCertificate.rankTree
      (wordPrefix (columnSum d L) 5) = some 2 :=
    of_decide_eq_true
      ((List.all_eq_true.mp five_nine_parent_lookups)
        (wordPrefix (columnSum d L) 5) hbad)
  have hwidths : NeighborFiveRankCertificate.rankTree.All
      (fun w _r => w.length = 5 ∧
        EarlierFiveAncestryCuts.shortWidthConflict w = true) := by
    simpa only [NeighborFiveRankCertificate.shortWidthConflict,
      EarlierFiveAncestryCuts.shortWidthConflict] using
      NeighborFiveRankCertificate.checked_widths
  have htime := EarlierFiveAncestryCuts.numeric_time_le_rank
    NeighborFiveRankCertificate.rankTree
    NeighborFiveRankCertificate.checked_rows hwidths
    n hn t d L 2 hd hL hr
  omega

#print axioms five_nine_parent_lookups
#print axioms numeric_after_three_no_nine_parent
end P196.Direct196Nongrowth.BoundaryNineRankReuse
