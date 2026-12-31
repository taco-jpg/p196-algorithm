import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from five already saved terminal a=1 packets.
These exact 386 distinct inputs are not re-enumerated by an external search.
The literal equalities are proved by the Lean kernel. An actual-orbit
exclusion is asserted only for the separately certified twelve-node subgraph.
-/
namespace Actual196C2BOneTerminalAOneSavedRows02

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [10,5,15,10,0,17] = [[5,2,17,14,9,18],[9,15,18,10,9,7]] ∧
    prefixPredecessors [10,5,15,10,9,17] = [[5,2,17,14,14,8],[9,15,18,1,8,9],[9,15,18,1,8,18],[9,15,18,1,17,18],[9,15,18,10,8,9],[9,15,18,10,8,18],[9,15,18,10,17,18]] ∧
    prefixPredecessors [10,14,6,1,0,8] = [[5,7,3,0,10,3]] ∧
    prefixPredecessors [10,14,6,1,0,17] = [[5,7,3,0,10,8]] ∧
    prefixPredecessors [10,14,6,10,0,8] = [[5,7,3,5,0,4]] ∧
    prefixPredecessors [10,14,6,10,0,17] = [[5,7,3,5,0,8]] ∧
    prefixPredecessors [10,14,6,10,9,17] = [[5,7,3,5,4,18]] ∧
    prefixPredecessors [10,14,15,1,0,8] = [[5,7,7,10,9,13]] ∧
    prefixPredecessors [10,14,15,1,0,17] = [[5,7,7,10,9,18]] ∧
    prefixPredecessors [10,14,15,10,0,8] = [] ∧
    prefixPredecessors [10,14,15,10,0,17] = [] ∧
    prefixPredecessors [10,14,15,10,9,17] = [[5,7,7,15,4,8],[5,7,7,15,9,8]] ∧
    prefixPredecessors [10,5,6,1,0,9] = [[5,2,13,0,0,4],[9,15,0,10,9,9],[9,15,9,10,9,9]] ∧
    prefixPredecessors [10,5,6,1,0,18] = [[5,2,13,0,0,9],[9,15,0,10,9,8],[9,15,9,10,9,8]] ∧
    prefixPredecessors [10,5,6,10,0,9] = [[5,2,13,4,10,4],[5,2,13,4,10,9],[9,15,0,9,10,8],[9,15,0,9,10,17]] ∧
    prefixPredecessors [10,5,6,10,0,18] = [[5,2,13,4,10,8]] ∧
    prefixPredecessors [10,5,6,10,9,18] = [[5,2,13,4,14,18]] ∧
    prefixPredecessors [10,5,15,1,0,9] = [] ∧
    prefixPredecessors [10,5,15,1,0,18] = [] ∧
    prefixPredecessors [10,5,15,10,0,9] = [[5,2,17,14,9,14],[9,15,18,10,9,9]] ∧
    prefixPredecessors [10,5,15,10,0,18] = [[5,2,17,14,9,18],[9,15,18,10,9,8]] ∧
    prefixPredecessors [10,5,15,10,9,18] = [[5,2,17,14,14,8],[9,15,18,1,8,9],[9,15,18,10,8,9]] ∧
    prefixPredecessors [10,14,6,1,0,9] = [[5,7,3,0,10,4],[5,7,3,0,10,9]] ∧
    prefixPredecessors [10,14,6,1,0,18] = [[5,7,3,0,10,8]] ∧
    prefixPredecessors [10,14,6,10,0,9] = [[5,7,3,5,0,4]] ∧
    prefixPredecessors [10,14,6,10,0,18] = [[5,7,3,5,0,9]] ∧
    prefixPredecessors [10,14,6,10,9,18] = [] ∧
    prefixPredecessors [10,14,15,1,0,9] = [[5,7,7,10,9,14]] ∧
    prefixPredecessors [10,14,15,1,0,18] = [[5,7,7,10,9,18]] ∧
    prefixPredecessors [10,14,15,10,0,9] = [] ∧
    prefixPredecessors [10,14,15,10,0,18] = [] ∧
    prefixPredecessors [10,14,15,10,9,18] = [[5,7,7,15,4,9],[5,7,7,15,9,8]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [10,5,6,3,5,4] = [[5,2,13,1,2,12],[9,15,0,3,2,2],[9,15,0,3,2,11],[9,15,0,3,11,2],[9,15,0,3,11,11],[9,15,0,12,2,2],[9,15,0,12,2,11],[9,15,0,12,11,2],[9,15,0,12,11,11],[9,15,9,12,2,2],[9,15,9,12,2,11],[9,15,9,12,11,2],[9,15,9,12,11,11]] ∧
    prefixPredecessors [10,5,6,3,5,13] = [[5,2,13,1,2,16]] ∧
    prefixPredecessors [10,5,6,3,14,4] = [[5,2,13,1,7,2]] ∧
    prefixPredecessors [10,5,6,3,14,13] = [[5,2,13,1,7,6]] ∧
    prefixPredecessors [10,5,6,12,5,4] = [[5,2,13,5,12,11]] ∧
    prefixPredecessors [10,5,6,12,5,13] = [[5,2,13,5,12,16]] ∧
    prefixPredecessors [10,5,6,12,14,4] = [[5,2,13,5,17,1]] ∧
    prefixPredecessors [10,5,6,12,14,13] = [[5,2,13,5,17,6]] ∧
    prefixPredecessors [10,5,15,3,5,4] = [[5,2,17,11,2,2]] ∧
    prefixPredecessors [10,5,15,3,5,13] = [[5,2,17,11,2,6]] ∧
    prefixPredecessors [10,5,15,3,14,4] = [[5,2,17,11,6,12]] ∧
    prefixPredecessors [10,5,15,3,14,13] = [[5,2,17,11,6,16]] ∧
    prefixPredecessors [10,5,15,12,5,4] = [[5,2,17,15,12,1],[9,15,18,3,2,2],[9,15,18,3,2,11],[9,15,18,3,11,2],[9,15,18,3,11,11],[9,15,18,12,2,2],[9,15,18,12,2,11],[9,15,18,12,11,2],[9,15,18,12,11,11]] ∧
    prefixPredecessors [10,5,15,12,5,13] = [[5,2,17,15,12,6]] ∧
    prefixPredecessors [10,5,15,12,14,4] = [[5,2,17,15,16,11]] ∧
    prefixPredecessors [10,5,15,12,14,13] = [[5,2,17,15,16,16]] ∧
    prefixPredecessors [10,14,6,3,5,4] = [[5,7,3,1,12,11]] ∧
    prefixPredecessors [10,14,6,3,5,13] = [[5,7,3,1,12,16]] ∧
    prefixPredecessors [10,14,6,3,14,4] = [[5,7,3,1,17,1]] ∧
    prefixPredecessors [10,14,6,3,14,13] = [[5,7,3,1,17,6]] ∧
    prefixPredecessors [10,14,6,12,5,4] = [[5,7,3,6,2,12]] ∧
    prefixPredecessors [10,14,6,12,5,13] = [[5,7,3,6,2,16]] ∧
    prefixPredecessors [10,14,6,12,14,4] = [[5,7,3,6,7,2]] ∧
    prefixPredecessors [10,14,6,12,14,13] = [[5,7,3,6,7,6]] ∧
    prefixPredecessors [10,14,15,3,5,4] = [[5,7,7,11,12,1]] ∧
    prefixPredecessors [10,14,15,3,5,13] = [[5,7,7,11,12,6]] ∧
    prefixPredecessors [10,14,15,3,14,4] = [[5,7,7,11,16,11]] ∧
    prefixPredecessors [10,14,15,3,14,13] = [[5,7,7,11,16,16]] ∧
    prefixPredecessors [10,14,15,12,5,4] = [[5,7,7,16,2,2]] ∧
    prefixPredecessors [10,14,15,12,5,13] = [[5,7,7,16,2,6]] ∧
    prefixPredecessors [10,14,15,12,14,4] = [[5,7,7,16,6,12]] ∧
    prefixPredecessors [10,14,15,12,14,13] = [[5,7,7,16,6,16]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [10,5,6,3,5,9] = [[5,2,13,1,2,9],[5,2,13,1,2,14],[9,15,0,3,2,7],[9,15,0,3,2,16],[9,15,0,3,11,7],[9,15,0,3,11,16],[9,15,0,12,2,7],[9,15,0,12,2,16],[9,15,0,12,11,7],[9,15,0,12,11,16],[9,15,9,12,2,7],[9,15,9,12,2,16],[9,15,9,12,11,7],[9,15,9,12,11,16]] ∧
    prefixPredecessors [10,5,6,3,5,18] = [] ∧
    prefixPredecessors [10,5,6,3,14,18] = [[5,2,13,1,7,9]] ∧
    prefixPredecessors [10,5,6,12,5,9] = [[5,2,13,5,12,14]] ∧
    prefixPredecessors [10,5,6,12,5,18] = [[5,2,13,5,12,18]] ∧
    prefixPredecessors [10,5,6,12,14,18] = [[5,2,13,5,17,8]] ∧
    prefixPredecessors [10,5,15,3,5,9] = [[5,2,17,11,2,4]] ∧
    prefixPredecessors [10,5,15,3,5,18] = [[5,2,17,11,2,9]] ∧
    prefixPredecessors [10,5,15,3,14,18] = [] ∧
    prefixPredecessors [10,5,15,12,5,9] = [[5,2,17,15,12,4],[5,2,17,15,12,9],[9,15,18,3,2,7],[9,15,18,3,2,16],[9,15,18,3,11,7],[9,15,18,3,11,16],[9,15,18,12,2,7],[9,15,18,12,2,16],[9,15,18,12,11,7],[9,15,18,12,11,16]] ∧
    prefixPredecessors [10,5,15,12,5,18] = [[5,2,17,15,12,8]] ∧
    prefixPredecessors [10,5,15,12,14,18] = [[5,2,17,15,16,18]] ∧
    prefixPredecessors [10,14,6,3,5,9] = [[5,7,3,1,12,14]] ∧
    prefixPredecessors [10,14,6,3,5,18] = [[5,7,3,1,12,18]] ∧
    prefixPredecessors [10,14,6,3,14,18] = [[5,7,3,1,17,8]] ∧
    prefixPredecessors [10,14,6,12,5,9] = [[5,7,3,6,2,9],[5,7,3,6,2,14]] ∧
    prefixPredecessors [10,14,6,12,5,18] = [] ∧
    prefixPredecessors [10,14,6,12,14,18] = [[5,7,3,6,7,9]] ∧
    prefixPredecessors [10,14,15,3,5,9] = [[5,7,7,11,12,4],[5,7,7,11,12,9]] ∧
    prefixPredecessors [10,14,15,3,5,18] = [[5,7,7,11,12,8]] ∧
    prefixPredecessors [10,14,15,3,14,18] = [[5,7,7,11,16,18]] ∧
    prefixPredecessors [10,14,15,12,5,9] = [[5,7,7,16,2,4]] ∧
    prefixPredecessors [10,14,15,12,5,18] = [[5,7,7,16,2,9]] ∧
    prefixPredecessors [10,14,15,12,14,18] = [] ∧
    prefixPredecessors [3,10,5,17,1,0] = [[1,15,2,8,10,9]] ∧
    prefixPredecessors [3,10,5,17,1,3] = [[1,15,2,8,10,11]] ∧
    prefixPredecessors [3,10,8,4,6,15] = [[1,15,3,12,2,17]] ∧
    prefixPredecessors [3,10,8,4,6,17] = [[1,15,3,12,2,18]] ∧
    prefixPredecessors [3,10,8,4,9,0] = [[1,15,3,12,4,0]] ∧
    prefixPredecessors [3,10,8,4,9,2] = [[1,15,3,12,4,1],[1,15,3,12,9,0]] ∧
    prefixPredecessors [3,12,10,14,6,5] = [[1,16,4,17,2,12]] ∧
    prefixPredecessors [3,12,10,16,16,0] = [[1,16,4,18,7,10]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [3,12,10,14,6,7] = [[1,16,4,17,2,13]] ∧
    prefixPredecessors [3,12,10,16,16,2] = [[1,16,4,18,7,11]] ∧
    prefixPredecessors [3,12,13,4,1,15] = [[1,16,6,2,0,17]] ∧
    prefixPredecessors [3,12,13,9,1,5] = [[1,16,6,4,10,12]] ∧
    prefixPredecessors [3,12,13,4,1,18] = [] ∧
    prefixPredecessors [3,12,13,9,1,8] = [[1,16,6,4,10,13]] ∧
    prefixPredecessors [3,12,13,4,4,0] = [[1,16,6,2,2,0]] ∧
    prefixPredecessors [3,12,13,9,3,10] = [[1,16,6,4,11,14]] ∧
    prefixPredecessors [3,12,13,4,4,3] = [[1,16,6,2,2,1],[12,18,4,0,13,9],[12,18,13,0,13,9],[12,18,13,9,13,9]] ∧
    prefixPredecessors [3,12,13,9,3,13] = [[1,16,6,4,11,16]] ∧
    prefixPredecessors [3,10,5,17,1,1] = [[1,15,2,8,10,10]] ∧
    prefixPredecessors [3,10,8,4,6,18] = [] ∧
    prefixPredecessors [3,10,8,4,9,3] = [[1,15,3,12,4,1],[1,15,3,12,9,1]] ∧
    prefixPredecessors [3,12,10,14,6,8] = [[1,16,4,17,2,14]] ∧
    prefixPredecessors [3,12,13,4,1,16] = [[1,16,6,2,0,18]] ∧
    prefixPredecessors [3,12,13,9,1,6] = [[1,16,6,4,10,12]] ∧
    prefixPredecessors [3,12,13,4,4,1] = [[1,16,6,2,2,0]] ∧
    prefixPredecessors [3,12,13,9,3,11] = [[1,16,6,4,11,15]] ∧
    prefixPredecessors [3,10,5,17,1,2] = [[1,15,2,8,10,10]] ∧
    prefixPredecessors [3,10,5,17,1,4] = [[1,15,2,8,10,11]] ∧
    prefixPredecessors [3,10,8,4,6,16] = [[1,15,3,12,2,18]] ∧
    prefixPredecessors [3,10,8,4,9,1] = [[1,15,3,12,4,0],[1,15,3,12,9,0]] ∧
    prefixPredecessors [3,10,8,4,9,4] = [[1,15,3,12,4,2],[1,15,3,12,9,1]] ∧
    prefixPredecessors [3,12,10,14,6,6] = [[1,16,4,17,2,13]] ∧
    prefixPredecessors [3,12,10,16,16,1] = [[1,16,4,18,7,10]] ∧
    prefixPredecessors [3,12,10,14,6,9] = [[1,16,4,17,2,9],[1,16,4,17,2,14]] ∧
    prefixPredecessors [3,12,10,16,16,3] = [[1,16,4,18,7,11]] ∧
    prefixPredecessors [3,12,13,4,1,17] = [[1,16,6,2,0,18]] ∧
    prefixPredecessors [3,12,13,9,1,7] = [[1,16,6,4,10,13]] ∧
    prefixPredecessors [3,12,13,9,1,9] = [[1,16,6,4,10,14]] ∧
    prefixPredecessors [3,12,13,4,4,2] = [[1,16,6,2,2,1]] ∧
    prefixPredecessors [3,12,13,9,3,12] = [[1,16,6,4,11,15]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows02.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows02.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows02.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows02.rows_03

end Actual196C2BOneTerminalAOneSavedRows02
