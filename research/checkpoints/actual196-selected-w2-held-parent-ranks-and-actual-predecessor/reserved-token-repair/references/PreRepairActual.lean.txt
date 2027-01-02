import P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks
import P196.Actual196BSecondNongrowingRootOneLowFourStepMode
import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Direct196Overflow.ZeroGapBWhole

/-!
SOURCE_ONLY_UNCOMPILED.
The original head-one factory supplies the SAME literal predecessor at t-1.
Only the34 previously held rank<=3 parents are excluded; all62 remaining
parents, the canonical predecessor, its width and complete forward map remain.
The selected earlier trace already supplies late98 and width24, so this
50/15 generic interface adds no premise when applied to that retained row.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn.Certificate Agent124.PrefixK
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
open P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenParentRanks

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000

theorem actual_w2_surviving_parent
    (t L : Nat) (d : Nat → Nat)
    (late : 50≤t) (room : 15≤L)
    (canonical : Canonical (orbit 196 t) d L)
    (prefix : wordPrefix (columnSum d L) 14=[1,6,9,11,9,4,1,14,11,17,4,5,7,10]) :
    Canonical (orbit 196 t) d L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i,i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 14 ∈ survivingParents := by
  have head := ZeroGapBWhole.prefix_value (columnSum d L) 14
    [1,6,9,11,9,4,1,14,11,17,4,5,7,10] prefix 0 (by decide)
  change columnSum d L 0=1 at head
  obtain ⟨e,K,earlier,width,mapped,growing⟩ :=
    actual_head_one_growing_predecessor t L d (by omega) (by omega) canonical head
  have oneWidth : K+1=L := by
    simpa [nextWidth,growing] using width
  have parentRoom : 14≤K := by omega
  have targetRoom : 14≤L := by omega
  have admissible : Admissible K (columnSum e K) :=
    canonical_admissible _ _ _ earlier
  have compatible := actual_longCompatible (columnSum e K) K 14
    admissible (by decide) parentRoom
  have projected := projectK_congr 14
    (nextColumns (columnSum e K) K) (columnSum d L) L mapped
  have prefixEq :
      wordPrefix (nextColumns (columnSum e K) K) 14=wordPrefix (columnSum d L) 14 :=
    (projectK_long 14 (nextColumns (columnSum e K) K) L targetRoom).symm.trans
      (projected.trans (projectK_long 14 (columnSum d L) L targetRoom))
  rw [prefixEq,prefix] at compatible
  have edge : LongEdge 14 [1,6,9,11,9,4,1,14,11,17,4,5,7,10] (wordPrefix (columnSum e K) 14) :=
    ⟨by decide,compatible⟩
  have alternatives := w2_parent_alternatives (wordPrefix (columnSum e K) 14) edge
  have surviving : wordPrefix (columnSum e K) 14 ∈ survivingParents := by
    rcases alternatives with rejected | remaining
    · obtain ⟨_same,q,path⟩ := actual_recent_prefix_predecessors
        (t-1) K 14 4 e (by decide) (by omega) (by omega) earlier
      have bound := rejected_parent_paths_bound 4 (wordPrefix (columnSum e K) 14)
        q rejected path
      omega
    · exact remaining
  exact ⟨canonical,e,K,earlier,oneWidth,width,mapped,growing,surviving⟩

#print axioms P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent.actual_w2_surviving_parent

end P196.Actual196NongrowthAdjacency.NonfullBSelectedEarlierFourteenActualParent
