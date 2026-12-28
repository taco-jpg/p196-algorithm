import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! SOURCE_ONLY_UNCOMPILED. The two full predecessor lists and five-node
finite closure are transcribed from saved projection 6f369f7c3dafefdde4a275d288f23b1d0bf2b87c.
The existing ranks 2,2,1,1,0 are retained. No inverse or rank computation
was performed during construction. The ordinary decide declarations below
have not been evaluated; their native verification remains separate. -/
namespace P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def rootFourteen : Word := [14,2,9,9,14]
def rootNine : Word := [14,2,9,9,9]
def finiteFourteen : Word := [7,1,4,14,16]
def finiteNine : Word := [7,1,4,14,14]
def rankTree : RankTree :=
  RankTree.node 2939944 [3,10,11,16,17] 1
    (RankTree.node 2939943 [3,10,11,16,16] 1
      (RankTree.node 2711270 [1,15,5,8,8] 0 RankTree.empty RankTree.empty)
      RankTree.empty)
    (RankTree.node 3396929 [7,1,4,14,14] 2
      RankTree.empty
      (RankTree.node 3396931 [7,1,4,14,16] 2 RankTree.empty RankTree.empty))

theorem exact_fourteen_predecessors :
    prefixPredecessors rootFourteen = [[7,1,4,9,17],finiteFourteen] := by decide

theorem exact_nine_predecessors :
    prefixPredecessors rootNine = [[7,1,4,9,9],[7,1,4,9,14],finiteNine] := by decide

theorem checked_rows : CheckedRows rankTree prefixPredecessors := by
  unfold CheckedRows
  decide

theorem checked_widths :
    rankTree.All (fun p _r => p.length = 5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict p = true) := by decide

theorem finite_ranks :
    lookup rankTree finiteFourteen = some 2 ∧
      lookup rankTree finiteNine = some 2 := by decide

#print axioms exact_fourteen_predecessors
#print axioms exact_nine_predecessors
#print axioms checked_rows
#print axioms checked_widths
#print axioms finite_ranks
end P196.Direct196Nongrowth.ForcedGrowingPrefixPredecessorCertificate
