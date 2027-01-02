import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound

/-!
SOURCE_ONLY_UNCOMPILED.
One genuine original196 predecessor excludes the two exact earlier rows
on the SAME supplied canonical row. The intrinsic width condition is
4*14<=t-1+11 and follows from the stated threshold t>=46.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
open P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem actual_correlated_earlier_fourteen_family_impossible
    (t L : Nat) (d : Nat → Nat)
    (late : 46≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,9,12,7,4,15,7,0] ∨
      wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,9,4,17,9]) : False := by
  obtain ⟨_sameCanonical,q,path⟩ := actual_recent_prefix_predecessors
    t L 14 1 d (by decide) (by omega) (by omega) canonical
  have bound := correlated_earlier_fourteen_paths_bound
    1 (wordPrefix (columnSum d L) 14) q choice path
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry.actual_correlated_earlier_fourteen_family_impossible

end P196.Actual196NongrowthAdjacency.NonfullBCorrelatedEarlierFourteenActualAncestry
