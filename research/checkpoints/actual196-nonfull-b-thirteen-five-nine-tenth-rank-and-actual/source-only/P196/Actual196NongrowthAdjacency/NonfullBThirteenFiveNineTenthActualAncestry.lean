import P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
import P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound
import Lean.PrivateName

/-!
SOURCE_ONLY_UNCOMPILED.
Four genuine original196 predecessor edges contradict the complete rank3
certificate. Reuse the accepted canonical recent-prefix path theorem;
no supplied ancestry, new recurrence, or independent canonical row is assumed.
-/
namespace P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge CarryHistory
open OverflowCarryNormalization
open SevenColumnProjection SevenColumn.Certificate Agent124.PrefixK
open P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthRankBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

macro "tenActualEarlier[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  let owner := `P196.Actual196NongrowthAdjacency.FreshFourteenNineColumnActualAncestry
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

theorem actual_thirteen_five_nine_tenth_family_impossible
    (t L c : Nat) (d : Nat → Nat)
    (late : 33≤t) (canonical : Canonical (orbit 196 t) d L)
    (choice : c=14 ∨ c=15)
    (word : wordPrefix (columnSum d L) 10=[10,12,18,11,17,17,13,5,9,c]) : False := by
  obtain ⟨q,path⟩ := tenActualEarlier[canonical_recent_prefix_path]
    t L 10 4 d (by decide) (by omega) (by omega) canonical
  rw [word] at path
  have bound := thirteen_five_nine_tenth_paths_bound 4 c q choice path
  omega

#print axioms P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry.actual_thirteen_five_nine_tenth_family_impossible

end P196.Actual196NongrowthAdjacency.NonfullBThirteenFiveNineTenthActualAncestry
