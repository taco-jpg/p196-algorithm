import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound

/-!
SOURCE_ONLY_UNCOMPILED.
One genuine original196 predecessor excludes the exact Q7eight/Q8zero
tenth-prefix family at t>=30, on the SAME supplied canonical row.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
open P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem actual_fourteen_eight_zero_tenth_family_impossible
    (t L c : Nat) (d : Nat → Nat)
    (late : 30≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : (c=2 ∨ c=3 ∨ c=4 ∨ c=11 ∨ c=12 ∨ c=13))
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,14,8,0,c]) : False := by
  obtain ⟨_sameCanonical,q,path⟩ := actual_recent_prefix_predecessors
    t L 10 1 d (by decide) (by omega) (by omega) canonical
  rw [word] at path
  have bound := fourteen_eight_zero_tenth_paths_bound 1 c q choice path
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry.actual_fourteen_eight_zero_tenth_family_impossible

end P196.Actual196NongrowthAdjacency.NonfullBFourteenEightZeroTenthActualAncestry
