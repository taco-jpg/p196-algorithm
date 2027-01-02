import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound

/-!
SOURCE_ONLY_UNCOMPILED.
Four genuine original196 predecessor edges exclude the remaining exact
q13/V7three/f8seven tenth-prefix families. Reuse the original public recent
predecessor theorem on the SAME supplied canonical row.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
open P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem actual_thirteen_seven_tenth_family_impossible
    (t L a b c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : ((a=5 ∧ b=9 ∧ (c=1 ∨ c=2)) ∨
      ((a=5 ∨ a=14) ∧ b=18 ∧ (c=1 ∨ c=2 ∨ c=10 ∨ c=11))))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,a,b,c]) : False := by
  obtain ⟨_sameCanonical,q,path⟩ := actual_recent_prefix_predecessors
    t L 10 4 d (by decide) (by omega) (by omega) canonical
  rw [word] at path
  have bound := thirteen_seven_tenth_paths_bound 4 a b c q choice path
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry.actual_thirteen_seven_tenth_family_impossible

end P196.Actual196NongrowthAdjacency.NonfullBThirteenSevenTenthActualAncestry
