import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from five already saved terminal a=1 packets.
These exact 386 distinct inputs are not re-enumerated by an external search.
The literal equalities are proved by the Lean kernel. An actual-orbit
exclusion is asserted only for the separately certified twelve-node subgraph.
-/
namespace Actual196C2BOneTerminalAOneSavedRows00

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [10,12,4,0,5,2] = [[5,6,2,0,2,11]] ∧
    prefixPredecessors [10,12,4,0,5,3] = [[5,6,2,0,2,11]] ∧
    prefixPredecessors [10,12,4,0,5,11] = [[5,6,2,0,2,15]] ∧
    prefixPredecessors [10,12,4,0,5,12] = [[5,6,2,0,2,16]] ∧
    prefixPredecessors [10,12,4,0,14,2] = [[5,6,2,0,7,1]] ∧
    prefixPredecessors [10,12,4,0,14,3] = [[5,6,2,0,7,1]] ∧
    prefixPredecessors [10,12,4,0,14,11] = [[5,6,2,0,7,5]] ∧
    prefixPredecessors [10,12,4,0,14,12] = [[5,6,2,0,7,6]] ∧
    prefixPredecessors [10,12,13,0,5,2] = [[5,6,6,10,2,1]] ∧
    prefixPredecessors [10,12,13,0,5,3] = [[5,6,6,10,2,1]] ∧
    prefixPredecessors [10,12,13,0,5,11] = [[5,6,6,10,2,5]] ∧
    prefixPredecessors [10,12,13,0,5,12] = [[5,6,6,10,2,6]] ∧
    prefixPredecessors [10,12,13,0,14,2] = [[5,6,6,10,6,11]] ∧
    prefixPredecessors [10,12,13,0,14,3] = [[5,6,6,10,6,11]] ∧
    prefixPredecessors [10,12,13,0,14,11] = [[5,6,6,10,6,15]] ∧
    prefixPredecessors [10,12,13,0,14,12] = [[5,6,6,10,6,16]] ∧
    prefixPredecessors [10,12,13,9,14,2] = [[5,6,6,9,17,0],[5,6,6,14,16,10]] ∧
    prefixPredecessors [10,12,13,9,14,3] = [[5,6,6,9,17,1],[5,6,6,14,16,11]] ∧
    prefixPredecessors [10,12,13,9,14,11] = [[5,6,6,9,17,5],[5,6,6,14,16,15]] ∧
    prefixPredecessors [10,12,13,9,14,12] = [[5,6,6,9,17,5],[5,6,6,14,16,15]] ∧
    prefixPredecessors [5,6,2,0,2,11] = [[2,13,0,10,0,15]] ∧
    prefixPredecessors [5,6,2,0,2,15] = [[2,13,0,10,0,17]] ∧
    prefixPredecessors [5,6,2,0,2,16] = [[2,13,0,10,0,18]] ∧
    prefixPredecessors [5,6,2,0,7,1] = [[2,13,0,10,3,0]] ∧
    prefixPredecessors [5,6,2,0,7,5] = [[2,13,0,10,3,2]] ∧
    prefixPredecessors [5,6,2,0,7,6] = [[2,13,0,10,3,3]] ∧
    prefixPredecessors [5,6,6,10,2,1] = [[2,13,2,15,0,10]] ∧
    prefixPredecessors [5,6,6,10,2,5] = [[2,13,2,15,0,12]] ∧
    prefixPredecessors [5,6,6,10,2,6] = [[2,13,2,15,0,13]] ∧
    prefixPredecessors [5,6,6,10,6,11] = [[2,13,2,15,2,15],[14,1,5,5,1,9],[14,1,5,14,1,9],[14,1,14,5,1,9],[14,1,14,14,1,9],[14,10,5,5,1,9],[14,10,5,14,1,9],[14,10,14,5,1,9],[14,10,14,14,1,9]] ∧
    prefixPredecessors [5,6,6,10,6,15] = [[2,13,2,15,2,17]] ∧
    prefixPredecessors [5,6,6,10,6,16] = [[2,13,2,15,2,18]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [5,6,6,9,17,0] = [[2,13,2,9,18,9]] ∧
    prefixPredecessors [5,6,6,14,16,10] = [[2,13,2,17,7,15],[14,1,5,9,7,3],[14,1,5,9,7,12],[14,1,5,18,7,3],[14,1,5,18,7,12],[14,1,5,18,16,3],[14,1,5,18,16,12],[14,1,14,18,7,3],[14,1,14,18,7,12],[14,1,14,18,16,3],[14,1,14,18,16,12],[14,10,5,9,7,3],[14,10,5,9,7,12],[14,10,5,18,7,3],[14,10,5,18,7,12],[14,10,5,18,16,3],[14,10,5,18,16,12],[14,10,14,18,7,3],[14,10,14,18,7,12],[14,10,14,18,16,3],[14,10,14,18,16,12]] ∧
    prefixPredecessors [5,6,6,9,17,1] = [[2,13,2,9,18,10],[2,13,2,14,18,0]] ∧
    prefixPredecessors [5,6,6,14,16,11] = [[2,13,2,17,7,15],[14,1,5,9,7,4],[14,1,5,9,7,13],[14,1,5,18,7,4],[14,1,5,18,7,13],[14,1,5,18,16,4],[14,1,5,18,16,13],[14,1,14,18,7,4],[14,1,14,18,7,13],[14,1,14,18,16,4],[14,1,14,18,16,13],[14,10,5,9,7,4],[14,10,5,9,7,13],[14,10,5,18,7,4],[14,10,5,18,7,13],[14,10,5,18,16,4],[14,10,5,18,16,13],[14,10,14,18,7,4],[14,10,14,18,7,13],[14,10,14,18,16,4],[14,10,14,18,16,13]] ∧
    prefixPredecessors [5,6,6,9,17,5] = [[2,13,2,9,18,12],[2,13,2,14,18,2]] ∧
    prefixPredecessors [5,6,6,14,16,15] = [[2,13,2,17,7,17],[14,1,5,9,7,8],[14,1,5,9,7,17],[14,1,5,18,7,8],[14,1,5,18,7,17],[14,1,5,18,16,8],[14,1,5,18,16,17],[14,1,14,18,7,8],[14,1,14,18,7,17],[14,1,14,18,16,8],[14,1,14,18,16,17],[14,10,5,9,7,8],[14,10,5,9,7,17],[14,10,5,18,7,8],[14,10,5,18,7,17],[14,10,5,18,16,8],[14,10,5,18,16,17],[14,10,14,18,7,8],[14,10,14,18,7,17],[14,10,14,18,16,8],[14,10,14,18,16,17]] ∧
    prefixPredecessors [2,13,0,10,0,15] = [[1,6,10,4,10,7]] ∧
    prefixPredecessors [2,13,0,10,0,17] = [[1,6,10,4,10,8]] ∧
    prefixPredecessors [2,13,0,10,0,18] = [[1,6,10,4,10,8]] ∧
    prefixPredecessors [2,13,0,10,3,0] = [[1,6,10,4,11,9]] ∧
    prefixPredecessors [2,13,0,10,3,2] = [[1,6,10,4,11,10]] ∧
    prefixPredecessors [2,13,0,10,3,3] = [[1,6,10,4,11,11]] ∧
    prefixPredecessors [2,13,2,15,0,10] = [[1,6,11,7,0,5]] ∧
    prefixPredecessors [2,13,2,15,0,12] = [[1,6,11,7,0,6]] ∧
    prefixPredecessors [2,13,2,15,0,13] = [[1,6,11,7,0,6]] ∧
    prefixPredecessors [2,13,2,15,2,15] = [[1,6,11,7,1,7]] ∧
    prefixPredecessors [14,1,5,5,1,9] = [[7,0,12,12,0,4]] ∧
    prefixPredecessors [14,1,5,14,1,9] = [[7,0,12,16,10,4],[7,0,12,16,10,9]] ∧
    prefixPredecessors [14,1,14,5,1,9] = [[7,0,17,2,0,9],[7,0,17,2,0,14]] ∧
    prefixPredecessors [14,1,14,14,1,9] = [[7,0,17,6,10,14]] ∧
    prefixPredecessors [14,10,5,5,1,9] = [[7,5,2,12,10,4],[7,5,2,12,10,9]] ∧
    prefixPredecessors [14,10,5,14,1,9] = [[7,5,2,17,0,4]] ∧
    prefixPredecessors [14,10,14,5,1,9] = [[7,5,7,2,10,14]] ∧
    prefixPredecessors [14,10,14,14,1,9] = [[7,5,7,7,0,9],[7,5,7,7,0,14]] ∧
    prefixPredecessors [2,13,2,15,2,17] = [[1,6,11,7,1,8]] ∧
    prefixPredecessors [2,13,2,15,2,18] = [[1,6,11,7,1,9]] ∧
    prefixPredecessors [2,13,2,9,18,9] = [[1,6,11,4,9,4],[1,6,11,9,8,9],[1,6,11,9,8,14]] ∧
    prefixPredecessors [2,13,2,17,7,15] = [[1,6,11,8,3,17]] ∧
    prefixPredecessors [14,1,5,9,7,3] = [[7,0,12,14,3,1]] ∧
    prefixPredecessors [14,1,5,9,7,12] = [[7,0,12,14,3,6]] ∧
    prefixPredecessors [14,1,5,18,7,3] = [[7,0,12,18,13,1]] ∧
    prefixPredecessors [14,1,5,18,7,12] = [[7,0,12,18,13,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [14,1,5,18,16,3] = [[7,0,12,18,17,11]] ∧
    prefixPredecessors [14,1,5,18,16,12] = [[7,0,12,18,17,15]] ∧
    prefixPredecessors [14,1,14,18,7,3] = [[7,0,17,8,13,11]] ∧
    prefixPredecessors [14,1,14,18,7,12] = [[7,0,17,8,13,15]] ∧
    prefixPredecessors [14,1,14,18,16,3] = [[7,0,17,8,18,1]] ∧
    prefixPredecessors [14,1,14,18,16,12] = [[7,0,17,8,18,5]] ∧
    prefixPredecessors [14,10,5,9,7,3] = [[7,5,2,9,13,11],[7,5,2,14,13,1]] ∧
    prefixPredecessors [14,10,5,9,7,12] = [[7,5,2,9,13,15],[7,5,2,14,13,5]] ∧
    prefixPredecessors [14,10,5,18,7,3] = [] ∧
    prefixPredecessors [14,10,5,18,7,12] = [] ∧
    prefixPredecessors [14,10,5,18,16,3] = [] ∧
    prefixPredecessors [14,10,5,18,16,12] = [] ∧
    prefixPredecessors [14,10,14,18,7,3] = [[7,5,7,9,3,11]] ∧
    prefixPredecessors [14,10,14,18,7,12] = [[7,5,7,9,3,16]] ∧
    prefixPredecessors [14,10,14,18,16,3] = [[7,5,7,9,8,1]] ∧
    prefixPredecessors [14,10,14,18,16,12] = [[7,5,7,9,8,6]] ∧
    prefixPredecessors [2,13,2,9,18,10] = [[1,6,11,4,9,5],[1,6,11,9,8,15]] ∧
    prefixPredecessors [2,13,2,14,18,0] = [] ∧
    prefixPredecessors [14,1,5,9,7,4] = [[7,0,12,14,3,2]] ∧
    prefixPredecessors [14,1,5,9,7,13] = [[7,0,12,14,3,6]] ∧
    prefixPredecessors [14,1,5,18,7,4] = [[7,0,12,18,13,1]] ∧
    prefixPredecessors [14,1,5,18,7,13] = [[7,0,12,18,13,6]] ∧
    prefixPredecessors [14,1,5,18,16,4] = [[7,0,12,18,17,11]] ∧
    prefixPredecessors [14,1,5,18,16,13] = [[7,0,12,18,17,16]] ∧
    prefixPredecessors [14,1,14,18,7,4] = [[7,0,17,8,13,11]] ∧
    prefixPredecessors [14,1,14,18,7,13] = [[7,0,17,8,13,16]] ∧
    prefixPredecessors [14,1,14,18,16,4] = [[7,0,17,8,18,1]] ∧
    prefixPredecessors [14,1,14,18,16,13] = [[7,0,17,8,18,6]] ∧
    prefixPredecessors [14,10,5,9,7,4] = [[7,5,2,9,13,11],[7,5,2,14,13,1]] ∧
    prefixPredecessors [14,10,5,9,7,13] = [[7,5,2,9,13,16],[7,5,2,14,13,6]] ∧
    prefixPredecessors [14,10,5,18,7,4] = [] ∧
    prefixPredecessors [14,10,5,18,7,13] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [14,10,5,18,16,4] = [] ∧
    prefixPredecessors [14,10,5,18,16,13] = [] ∧
    prefixPredecessors [14,10,14,18,7,4] = [[7,5,7,9,3,12]] ∧
    prefixPredecessors [14,10,14,18,7,13] = [[7,5,7,9,3,16]] ∧
    prefixPredecessors [14,10,14,18,16,4] = [[7,5,7,9,8,2]] ∧
    prefixPredecessors [14,10,14,18,16,13] = [[7,5,7,9,8,6]] ∧
    prefixPredecessors [2,13,2,9,18,12] = [[1,6,11,4,9,6],[1,6,11,9,8,16]] ∧
    prefixPredecessors [2,13,2,14,18,2] = [] ∧
    prefixPredecessors [2,13,2,17,7,17] = [[1,6,11,8,3,18]] ∧
    prefixPredecessors [14,1,5,9,7,8] = [[7,0,12,14,3,4]] ∧
    prefixPredecessors [14,1,5,9,7,17] = [[7,0,12,14,3,8]] ∧
    prefixPredecessors [14,1,5,18,7,8] = [[7,0,12,18,13,3]] ∧
    prefixPredecessors [14,1,5,18,7,17] = [[7,0,12,18,13,8]] ∧
    prefixPredecessors [14,1,5,18,16,8] = [[7,0,12,18,17,13]] ∧
    prefixPredecessors [14,1,5,18,16,17] = [[7,0,12,18,17,18]] ∧
    prefixPredecessors [14,1,14,18,7,8] = [[7,0,17,8,13,13]] ∧
    prefixPredecessors [14,1,14,18,7,17] = [[7,0,17,8,13,18]] ∧
    prefixPredecessors [14,1,14,18,16,8] = [[7,0,17,8,18,3]] ∧
    prefixPredecessors [14,1,14,18,16,17] = [[7,0,17,8,18,8]] ∧
    prefixPredecessors [14,10,5,9,7,8] = [[7,5,2,9,13,13],[7,5,2,14,13,3]] ∧
    prefixPredecessors [14,10,5,9,7,17] = [[7,5,2,9,13,18],[7,5,2,14,13,8]] ∧
    prefixPredecessors [14,10,5,18,7,8] = [] ∧
    prefixPredecessors [14,10,5,18,7,17] = [] ∧
    prefixPredecessors [14,10,5,18,16,8] = [] ∧
    prefixPredecessors [14,10,5,18,16,17] = [] ∧
    prefixPredecessors [14,10,14,18,7,8] = [[7,5,7,9,3,14]] ∧
    prefixPredecessors [14,10,14,18,7,17] = [[7,5,7,9,3,18]] ∧
    prefixPredecessors [14,10,14,18,16,8] = [[7,5,7,9,8,4]] ∧
    prefixPredecessors [14,10,14,18,16,17] = [[7,5,7,9,8,8]] ∧
    prefixPredecessors [1,6,10,4,10,7] = [[10,5,14,9,0,7],[10,5,14,9,0,16],[10,14,14,9,0,7],[10,14,14,9,0,16]] ∧
    prefixPredecessors [1,6,10,4,10,8] = [[10,5,14,9,0,8],[10,5,14,9,0,17],[10,14,14,9,0,8],[10,14,14,9,0,17]] ∧
    prefixPredecessors [1,6,10,4,11,9] = [[10,5,14,9,1,8],[10,5,14,9,1,17],[10,14,14,9,1,8],[10,14,14,9,1,17]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows00.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows00.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows00.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows00.rows_03

end Actual196C2BOneTerminalAOneSavedRows00
