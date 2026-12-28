import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! SOURCE_ONLY_UNCOMPILED. Separate fourth-root exact row and two-node
finite nongrowing side chain, projected only from the saved4096-row result.
The fifth-root certificate remains unchanged. -/
namespace P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
def root : Word := [5,7,12,9,4]
def finiteParent : Word := [2,13,15,14,1]
def growingParent : Word := [14,2,9,9,14]
def rankTree : RankTree :=
  RankTree.node 2831590 [2,13,15,14,1] 1
    (RankTree.node 2654025 [1,6,17,16,10] 0 RankTree.empty RankTree.empty)
    RankTree.empty

theorem exact_root_predecessors :
    prefixPredecessors root=[finiteParent,growingParent] := by decide
theorem checked_rows : CheckedRows rankTree prefixPredecessors := by
  unfold CheckedRows
  decide
theorem checked_widths :
    rankTree.All (fun p _r => p.length=5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict p=true) := by decide
theorem parent_rank : lookup rankTree finiteParent=some 1 := by decide

#print axioms exact_root_predecessors
#print axioms checked_rows
#print axioms checked_widths
#print axioms parent_rank
end P196.Direct196Nongrowth.FourthEarlierPrefixPhaseExitCertificate
