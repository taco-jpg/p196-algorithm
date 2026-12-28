import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! SOURCE_ONLY_UNCOMPILED. Exact saved fifth-root row and its four finite
nongrowing side-closure words. No new inverse evaluation was performed.
Actual carry-phase and age transport remain separate. -/
namespace P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def root : Word := [5,7,12,9,9]
def finiteParents : List Word := [[2,13,15,14,4],[2,13,15,14,9]]
def growingParent : Word := [14,2,9,9,9]
def rankTree : RankTree := (RankTree.node 2831593 [2,13,15,14,4] 1
 (RankTree.node 2654029 [1,6,17,16,14] 0
 (RankTree.node 2654026 [1,6,17,16,11] 0
 RankTree.empty
 RankTree.empty)
 RankTree.empty)
 (RankTree.node 2831598 [2,13,15,14,9] 1
 RankTree.empty
 RankTree.empty))

theorem exact_root_predecessors :
    prefixPredecessors root=finiteParents++[growingParent] := by decide
theorem checked_rows : CheckedRows rankTree prefixPredecessors := by
  unfold CheckedRows
  decide
theorem checked_widths :
    rankTree.All (fun p _r => p.length=5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict p=true) := by decide
theorem parent_ranks :
    finiteParents.map (lookup rankTree)=[some 1,some 1] := by decide

#print axioms exact_root_predecessors
#print axioms checked_rows
#print axioms checked_widths
#print axioms parent_ranks
end P196.Direct196Nongrowth.FiveEarlierCyclePhaseExitCertificate
