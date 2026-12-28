import P196.Agent104P620Witness.PrefixInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Direct196Nongrowth.EarlierFiveAncestryCuts

/-! SOURCE_ONLY_UNCOMPILED. Fresh eighteen-row finite closures and one
prefix-local cycle from the single bounded five-root computation.
No historical row is recomputed by these new finite certificates.
The cycle is not a full-word or original196 realization. -/
namespace P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def finiteRoots : List Word := [[5,3,2,4,9],[5,3,2,4,14],[5,7,12,4,4]]
def rankTree : RankTree :=
(RankTree.node 2939966 [3,10,11,18,1] 1
 (RankTree.node 2711283 [1,15,5,9,2] 0
 (RankTree.node 2654001 [1,6,17,15,5] 0
 (RankTree.node 2646233 [1,5,15,5,8] 0
 (RankTree.node 2646232 [1,5,15,5,7] 0
 RankTree.empty
 RankTree.empty)
 RankTree.empty)
 (RankTree.node 2711281 [1,15,5,9,0] 0
 RankTree.empty
 RankTree.empty))
 (RankTree.node 2816025 [2,11,10,11,16] 1
 (RankTree.node 2816023 [2,11,10,11,14] 1
 (RankTree.node 2711285 [1,15,5,9,4] 0
 RankTree.empty
 RankTree.empty)
 RankTree.empty)
 (RankTree.node 2831543 [2,13,15,11,11] 1
 RankTree.empty
 RankTree.empty)))
 (RankTree.node 3180129 [5,7,12,4,4] 4
 (RankTree.node 3149088 [5,3,2,4,9] 2
 (RankTree.node 2939974 [3,10,11,18,9] 1
 (RankTree.node 2939969 [3,10,11,18,4] 1
 RankTree.empty
 RankTree.empty)
 RankTree.empty)
 (RankTree.node 3149093 [5,3,2,4,14] 2
 RankTree.empty
 RankTree.empty))
 (RankTree.node 3396981 [7,1,4,17,9] 2
 (RankTree.node 3396976 [7,1,4,17,4] 2
 RankTree.empty
 RankTree.empty)
 (RankTree.node 4317835 [14,2,9,14,9] 3
 RankTree.empty
 RankTree.empty))))

theorem checked_rows : CheckedRows rankTree prefixPredecessors := by
  unfold CheckedRows
  decide

theorem checked_widths :
    rankTree.All (fun p _r => p.length=5 ∧
      EarlierFiveAncestryCuts.shortWidthConflict p=true) := by
  decide

theorem root_ranks :
    finiteRoots.map (lookup rankTree) = [some 2,some 2,some 4] := by
  decide

def localCycle : List Word := [[5,7,12,9,9],
[14,2,9,9,9],
[7,1,4,9,9],
[3,10,11,14,9],
[12,16,4,9,9],
[6,8,2,4,9],
[15,11,9,13,5],
[7,15,14,6,2],
[16,17,15,9,11],
[8,8,17,14,5],
[4,4,8,17,2],
[2,2,4,8,11],
[11,0,13,4,7],
[5,10,6,2,3],
[2,15,2,11,1],
[1,7,11,5,0],
[10,15,5,0,0],
[5,7,12,9,9]]
def localCycleEdges : List (Word × Word) :=
  [([5,7,12,9,9],[14,2,9,9,9]),
([14,2,9,9,9],[7,1,4,9,9]),
([7,1,4,9,9],[3,10,11,14,9]),
([3,10,11,14,9],[12,16,4,9,9]),
([12,16,4,9,9],[6,8,2,4,9]),
([6,8,2,4,9],[15,11,9,13,5]),
([15,11,9,13,5],[7,15,14,6,2]),
([7,15,14,6,2],[16,17,15,9,11]),
([16,17,15,9,11],[8,8,17,14,5]),
([8,8,17,14,5],[4,4,8,17,2]),
([4,4,8,17,2],[2,2,4,8,11]),
([2,2,4,8,11],[11,0,13,4,7]),
([11,0,13,4,7],[5,10,6,2,3]),
([5,10,6,2,3],[2,15,2,11,1]),
([2,15,2,11,1],[1,7,11,5,0]),
([1,7,11,5,0],[10,15,5,0,0]),
([10,15,5,0,0],[5,7,12,9,9])]

theorem checked_local_cycle_edges :
    localCycleEdges.all (fun pq =>
      (prefixPredecessors pq.1).contains pq.2)=true := by
  decide

theorem local_cycle_closed :
    localCycle.headD []=[5,7,12,9,9] ∧
    localCycle.reverse.headD []=[5,7,12,9,9] ∧
    localCycleEdges.length=17 := by
  decide

#print axioms checked_rows
#print axioms checked_widths
#print axioms root_ranks
#print axioms checked_local_cycle_edges
#print axioms local_cycle_closed
end P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates
