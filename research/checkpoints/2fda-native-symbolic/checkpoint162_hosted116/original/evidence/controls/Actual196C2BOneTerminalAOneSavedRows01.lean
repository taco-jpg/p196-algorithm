import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from five already saved terminal a=1 packets.
These exact 386 distinct inputs are not re-enumerated by an external search.
The literal equalities are proved by the Lean kernel. An actual-orbit
exclusion is asserted only for the separately certified twelve-node subgraph.
-/
namespace Actual196C2BOneTerminalAOneSavedRows01

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,6,10,4,11,10] = [[10,5,14,9,1,9],[10,5,14,9,1,18],[10,14,14,9,1,9],[10,14,14,9,1,18]] ∧
    prefixPredecessors [1,6,10,4,11,11] = [[10,5,14,9,1,9],[10,14,14,9,1,9]] ∧
    prefixPredecessors [1,6,11,7,0,5] = [] ∧
    prefixPredecessors [1,6,11,7,0,6] = [] ∧
    prefixPredecessors [1,6,11,7,1,7] = [[10,5,6,1,0,7],[10,5,6,1,0,16],[10,5,6,10,0,7],[10,5,6,10,0,16],[10,5,6,10,9,16],[10,5,15,1,0,7],[10,5,15,1,0,16],[10,5,15,10,0,7],[10,5,15,10,0,16],[10,5,15,10,9,16],[10,14,6,1,0,7],[10,14,6,1,0,16],[10,14,6,10,0,7],[10,14,6,10,0,16],[10,14,6,10,9,16],[10,14,15,1,0,7],[10,14,15,1,0,16],[10,14,15,10,0,7],[10,14,15,10,0,16],[10,14,15,10,9,16]] ∧
    prefixPredecessors [7,0,12,12,0,4] = [] ∧
    prefixPredecessors [7,0,12,16,10,4] = [[3,10,5,18,4,12]] ∧
    prefixPredecessors [7,0,12,16,10,9] = [[3,10,5,18,4,9],[3,10,5,18,4,14]] ∧
    prefixPredecessors [7,0,17,2,0,9] = [[3,10,8,1,0,4]] ∧
    prefixPredecessors [7,0,17,2,0,14] = [[3,10,8,1,0,7]] ∧
    prefixPredecessors [7,0,17,6,10,14] = [[3,10,8,3,5,7]] ∧
    prefixPredecessors [7,5,2,12,10,4] = [[3,12,10,15,14,11]] ∧
    prefixPredecessors [7,5,2,12,10,9] = [[3,12,10,15,14,14]] ∧
    prefixPredecessors [7,5,2,17,0,4] = [] ∧
    prefixPredecessors [7,5,7,2,10,14] = [[3,12,13,0,15,6]] ∧
    prefixPredecessors [7,5,7,7,0,9] = [[3,12,13,3,0,4]] ∧
    prefixPredecessors [7,5,7,7,0,14] = [[3,12,13,3,0,7]] ∧
    prefixPredecessors [1,6,11,7,1,8] = [[10,5,6,1,0,8],[10,5,6,1,0,17],[10,5,6,10,0,8],[10,5,6,10,0,17],[10,5,6,10,9,17],[10,5,15,1,0,8],[10,5,15,1,0,17],[10,5,15,10,0,8],[10,5,15,10,0,17],[10,5,15,10,9,17],[10,14,6,1,0,8],[10,14,6,1,0,17],[10,14,6,10,0,8],[10,14,6,10,0,17],[10,14,6,10,9,17],[10,14,15,1,0,8],[10,14,15,1,0,17],[10,14,15,10,0,8],[10,14,15,10,0,17],[10,14,15,10,9,17]] ∧
    prefixPredecessors [1,6,11,7,1,9] = [[10,5,6,1,0,9],[10,5,6,1,0,18],[10,5,6,10,0,9],[10,5,6,10,0,18],[10,5,6,10,9,18],[10,5,15,1,0,9],[10,5,15,1,0,18],[10,5,15,10,0,9],[10,5,15,10,0,18],[10,5,15,10,9,18],[10,14,6,1,0,9],[10,14,6,1,0,18],[10,14,6,10,0,9],[10,14,6,10,0,18],[10,14,6,10,9,18],[10,14,15,1,0,9],[10,14,15,1,0,18],[10,14,15,10,0,9],[10,14,15,10,0,18],[10,14,15,10,9,18]] ∧
    prefixPredecessors [1,6,11,4,9,4] = [] ∧
    prefixPredecessors [1,6,11,9,8,9] = [[10,5,6,3,5,4],[10,5,6,3,5,13],[10,5,6,3,14,4],[10,5,6,3,14,13],[10,5,6,12,5,4],[10,5,6,12,5,13],[10,5,6,12,14,4],[10,5,6,12,14,13],[10,5,15,3,5,4],[10,5,15,3,5,13],[10,5,15,3,14,4],[10,5,15,3,14,13],[10,5,15,12,5,4],[10,5,15,12,5,13],[10,5,15,12,14,4],[10,5,15,12,14,13],[10,14,6,3,5,4],[10,14,6,3,5,13],[10,14,6,3,14,4],[10,14,6,3,14,13],[10,14,6,12,5,4],[10,14,6,12,5,13],[10,14,6,12,14,4],[10,14,6,12,14,13],[10,14,15,3,5,4],[10,14,15,3,5,13],[10,14,15,3,14,4],[10,14,15,3,14,13],[10,14,15,12,5,4],[10,14,15,12,5,13],[10,14,15,12,14,4],[10,14,15,12,14,13]] ∧
    prefixPredecessors [1,6,11,9,8,14] = [[10,5,6,3,5,9],[10,5,6,3,5,18],[10,5,6,3,14,18],[10,5,6,12,5,9],[10,5,6,12,5,18],[10,5,6,12,14,18],[10,5,15,3,5,9],[10,5,15,3,5,18],[10,5,15,3,14,18],[10,5,15,12,5,9],[10,5,15,12,5,18],[10,5,15,12,14,18],[10,14,6,3,5,9],[10,14,6,3,5,18],[10,14,6,3,14,18],[10,14,6,12,5,9],[10,14,6,12,5,18],[10,14,6,12,14,18],[10,14,15,3,5,9],[10,14,15,3,5,18],[10,14,15,3,14,18],[10,14,15,12,5,9],[10,14,15,12,5,18],[10,14,15,12,14,18]] ∧
    prefixPredecessors [1,6,11,8,3,17] = [] ∧
    prefixPredecessors [7,0,12,14,3,1] = [[3,10,5,17,1,0]] ∧
    prefixPredecessors [7,0,12,14,3,6] = [[3,10,5,17,1,3]] ∧
    prefixPredecessors [7,0,12,18,13,1] = [] ∧
    prefixPredecessors [7,0,12,18,13,5] = [] ∧
    prefixPredecessors [7,0,12,18,17,11] = [] ∧
    prefixPredecessors [7,0,12,18,17,15] = [] ∧
    prefixPredecessors [7,0,17,8,13,11] = [[3,10,8,4,6,15]] ∧
    prefixPredecessors [7,0,17,8,13,15] = [[3,10,8,4,6,17]] ∧
    prefixPredecessors [7,0,17,8,18,1] = [[3,10,8,4,9,0]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [7,0,17,8,18,5] = [[3,10,8,4,9,2]] ∧
    prefixPredecessors [7,5,2,9,13,11] = [[3,12,10,14,6,5]] ∧
    prefixPredecessors [7,5,2,14,13,1] = [[3,12,10,16,16,0]] ∧
    prefixPredecessors [7,5,2,9,13,15] = [[3,12,10,14,6,7]] ∧
    prefixPredecessors [7,5,2,14,13,5] = [[3,12,10,16,16,2]] ∧
    prefixPredecessors [7,5,7,9,3,11] = [[3,12,13,4,1,15],[3,12,13,9,1,5]] ∧
    prefixPredecessors [7,5,7,9,3,16] = [[3,12,13,4,1,18],[3,12,13,9,1,8]] ∧
    prefixPredecessors [7,5,7,9,8,1] = [[3,12,13,4,4,0],[3,12,13,9,3,10]] ∧
    prefixPredecessors [7,5,7,9,8,6] = [[3,12,13,4,4,3],[3,12,13,9,3,13]] ∧
    prefixPredecessors [1,6,11,4,9,5] = [] ∧
    prefixPredecessors [1,6,11,9,8,15] = [[10,5,6,3,5,9],[10,5,6,12,5,9],[10,5,15,3,5,9],[10,5,15,12,5,9],[10,14,6,3,5,9],[10,14,6,12,5,9],[10,14,15,3,5,9],[10,14,15,12,5,9]] ∧
    prefixPredecessors [7,0,12,14,3,2] = [[3,10,5,17,1,1]] ∧
    prefixPredecessors [7,0,12,18,13,6] = [] ∧
    prefixPredecessors [7,0,12,18,17,16] = [] ∧
    prefixPredecessors [7,0,17,8,13,16] = [[3,10,8,4,6,18]] ∧
    prefixPredecessors [7,0,17,8,18,6] = [[3,10,8,4,9,3]] ∧
    prefixPredecessors [7,5,2,9,13,16] = [[3,12,10,14,6,8]] ∧
    prefixPredecessors [7,5,2,14,13,6] = [[3,12,10,16,16,2]] ∧
    prefixPredecessors [7,5,7,9,3,12] = [[3,12,13,4,1,16],[3,12,13,9,1,6]] ∧
    prefixPredecessors [7,5,7,9,8,2] = [[3,12,13,4,4,1],[3,12,13,9,3,11]] ∧
    prefixPredecessors [1,6,11,4,9,6] = [] ∧
    prefixPredecessors [1,6,11,9,8,16] = [] ∧
    prefixPredecessors [1,6,11,8,3,18] = [] ∧
    prefixPredecessors [7,0,12,14,3,4] = [[3,10,5,17,1,2]] ∧
    prefixPredecessors [7,0,12,14,3,8] = [[3,10,5,17,1,4]] ∧
    prefixPredecessors [7,0,12,18,13,3] = [] ∧
    prefixPredecessors [7,0,12,18,13,8] = [] ∧
    prefixPredecessors [7,0,12,18,17,13] = [] ∧
    prefixPredecessors [7,0,12,18,17,18] = [] ∧
    prefixPredecessors [7,0,17,8,13,13] = [[3,10,8,4,6,16]] ∧
    prefixPredecessors [7,0,17,8,13,18] = [] ∧
    prefixPredecessors [7,0,17,8,18,3] = [[3,10,8,4,9,1]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [7,0,17,8,18,8] = [[3,10,8,4,9,4]] ∧
    prefixPredecessors [7,5,2,9,13,13] = [[3,12,10,14,6,6]] ∧
    prefixPredecessors [7,5,2,14,13,3] = [[3,12,10,16,16,1]] ∧
    prefixPredecessors [7,5,2,9,13,18] = [[3,12,10,14,6,9]] ∧
    prefixPredecessors [7,5,2,14,13,8] = [[3,12,10,16,16,3]] ∧
    prefixPredecessors [7,5,7,9,3,14] = [[3,12,13,4,1,17],[3,12,13,9,1,7]] ∧
    prefixPredecessors [7,5,7,9,3,18] = [[3,12,13,9,1,9]] ∧
    prefixPredecessors [7,5,7,9,8,4] = [[3,12,13,4,4,2],[3,12,13,9,3,12]] ∧
    prefixPredecessors [7,5,7,9,8,8] = [[3,12,13,4,4,4],[3,12,13,9,3,14]] ∧
    prefixPredecessors [10,5,14,9,0,7] = [[5,2,17,4,0,3]] ∧
    prefixPredecessors [10,5,14,9,0,16] = [[5,2,17,4,0,8],[9,15,8,10,9,6],[9,15,17,10,9,6]] ∧
    prefixPredecessors [10,14,14,9,0,7] = [[5,7,7,4,10,3]] ∧
    prefixPredecessors [10,14,14,9,0,16] = [[5,7,7,4,10,7]] ∧
    prefixPredecessors [10,5,14,9,0,8] = [[5,2,17,4,0,4]] ∧
    prefixPredecessors [10,5,14,9,0,17] = [[5,2,17,4,0,8],[9,15,8,10,9,7],[9,15,17,10,9,7]] ∧
    prefixPredecessors [10,14,14,9,0,8] = [[5,7,7,4,10,3]] ∧
    prefixPredecessors [10,14,14,9,0,17] = [[5,7,7,4,10,8]] ∧
    prefixPredecessors [10,5,14,9,1,8] = [[5,2,17,4,0,14],[5,2,17,9,0,4],[9,15,8,1,0,8],[9,15,8,1,0,17],[9,15,8,10,0,8],[9,15,8,10,0,17],[9,15,8,10,9,17],[9,15,17,1,0,8],[9,15,17,1,0,17],[9,15,17,10,0,8],[9,15,17,10,0,17],[9,15,17,10,9,17]] ∧
    prefixPredecessors [10,5,14,9,1,17] = [[5,2,17,4,0,18],[5,2,17,9,0,8]] ∧
    prefixPredecessors [10,14,14,9,1,8] = [[5,7,7,4,10,13]] ∧
    prefixPredecessors [10,14,14,9,1,17] = [[5,7,7,4,10,18]] ∧
    prefixPredecessors [10,5,14,9,1,9] = [[5,2,17,4,0,9],[5,2,17,4,0,14],[5,2,17,9,0,4],[9,15,8,1,0,9],[9,15,8,1,0,18],[9,15,8,10,0,9],[9,15,8,10,0,18],[9,15,8,10,9,18],[9,15,17,1,0,9],[9,15,17,1,0,18],[9,15,17,10,0,9],[9,15,17,10,0,18],[9,15,17,10,9,18]] ∧
    prefixPredecessors [10,5,14,9,1,18] = [[5,2,17,9,0,9]] ∧
    prefixPredecessors [10,14,14,9,1,9] = [[5,7,7,4,10,14]] ∧
    prefixPredecessors [10,14,14,9,1,18] = [[5,7,7,4,10,18]] ∧
    prefixPredecessors [10,5,6,1,0,7] = [[5,2,13,0,0,3]] ∧
    prefixPredecessors [10,5,6,1,0,16] = [[5,2,13,0,0,8],[9,15,0,10,9,6],[9,15,9,10,9,6]] ∧
    prefixPredecessors [10,5,6,10,0,7] = [[5,2,13,4,10,3],[9,15,0,9,10,6],[9,15,0,9,10,15]] ∧
    prefixPredecessors [10,5,6,10,0,16] = [[5,2,13,4,10,7]] ∧
    prefixPredecessors [10,5,6,10,9,16] = [[5,2,13,4,9,18],[5,2,13,4,14,17]] ∧
    prefixPredecessors [10,5,15,1,0,7] = [] ∧
    prefixPredecessors [10,5,15,1,0,16] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [10,5,15,10,0,7] = [[5,2,17,14,9,13]] ∧
    prefixPredecessors [10,5,15,10,0,16] = [[5,2,17,14,9,17],[9,15,18,10,9,6]] ∧
    prefixPredecessors [10,5,15,10,9,16] = [[5,2,17,14,14,7],[9,15,18,1,8,8],[9,15,18,1,8,17],[9,15,18,1,17,8],[9,15,18,1,17,17],[9,15,18,10,8,8],[9,15,18,10,8,17],[9,15,18,10,17,8],[9,15,18,10,17,17]] ∧
    prefixPredecessors [10,14,6,1,0,7] = [[5,7,3,0,10,3]] ∧
    prefixPredecessors [10,14,6,1,0,16] = [[5,7,3,0,10,7]] ∧
    prefixPredecessors [10,14,6,10,0,7] = [[5,7,3,5,0,3]] ∧
    prefixPredecessors [10,14,6,10,0,16] = [[5,7,3,5,0,8]] ∧
    prefixPredecessors [10,14,6,10,9,16] = [[5,7,3,5,4,18]] ∧
    prefixPredecessors [10,14,15,1,0,7] = [[5,7,7,10,9,13]] ∧
    prefixPredecessors [10,14,15,1,0,16] = [[5,7,7,10,9,17]] ∧
    prefixPredecessors [10,14,15,10,0,7] = [] ∧
    prefixPredecessors [10,14,15,10,0,16] = [] ∧
    prefixPredecessors [10,14,15,10,9,16] = [[5,7,7,15,4,8],[5,7,7,15,9,7]] ∧
    prefixPredecessors [3,10,5,18,4,12] = [[1,15,2,9,2,6]] ∧
    prefixPredecessors [3,10,5,18,4,9] = [[1,15,2,9,2,4]] ∧
    prefixPredecessors [3,10,5,18,4,14] = [[1,15,2,9,2,7]] ∧
    prefixPredecessors [3,10,8,1,0,4] = [[1,15,3,10,9,11],[12,7,1,0,0,4],[12,7,1,0,0,13],[12,7,10,0,0,4],[12,7,10,0,0,13],[12,7,10,9,9,13],[12,16,1,0,0,4],[12,16,1,0,0,13],[12,16,10,0,0,4],[12,16,10,0,0,13],[12,16,10,9,9,13]] ∧
    prefixPredecessors [3,10,8,1,0,7] = [[1,15,3,10,9,13],[12,7,1,0,0,7],[12,7,1,0,0,16],[12,7,10,0,0,7],[12,7,10,0,0,16],[12,7,10,9,9,16],[12,16,1,0,0,7],[12,16,1,0,0,16],[12,16,10,0,0,7],[12,16,10,0,0,16],[12,16,10,9,9,16]] ∧
    prefixPredecessors [3,10,8,3,5,7] = [[1,15,3,11,12,3],[12,7,1,2,3,4],[12,7,1,2,3,13],[12,7,1,2,12,4],[12,7,1,2,12,13],[12,7,1,11,3,4],[12,7,1,11,3,13],[12,7,1,11,12,4],[12,7,1,11,12,13],[12,7,10,2,3,4],[12,7,10,2,3,13],[12,7,10,2,12,4],[12,7,10,2,12,13],[12,7,10,11,3,4],[12,7,10,11,3,13],[12,7,10,11,12,4],[12,7,10,11,12,13],[12,16,1,2,3,4],[12,16,1,2,3,13],[12,16,1,2,12,4],[12,16,1,2,12,13],[12,16,1,11,3,4],[12,16,1,11,3,13],[12,16,1,11,12,4],[12,16,1,11,12,13],[12,16,10,2,3,4],[12,16,10,2,3,13],[12,16,10,2,12,4],[12,16,10,2,12,13],[12,16,10,11,3,4],[12,16,10,11,3,13],[12,16,10,11,12,4],[12,16,10,11,12,13]] ∧
    prefixPredecessors [3,12,10,15,14,11] = [[1,16,4,17,16,15]] ∧
    prefixPredecessors [3,12,10,15,14,14] = [[1,16,4,17,16,16]] ∧
    prefixPredecessors [3,12,13,0,15,6] = [[1,16,6,0,7,13]] ∧
    prefixPredecessors [3,12,13,3,0,4] = [[1,16,6,1,10,1]] ∧
    prefixPredecessors [3,12,13,3,0,7] = [[1,16,6,1,10,3]] ∧
    prefixPredecessors [10,5,6,1,0,8] = [[5,2,13,0,0,4]] ∧
    prefixPredecessors [10,5,6,1,0,17] = [[5,2,13,0,0,8],[9,15,0,10,9,7],[9,15,9,10,9,7]] ∧
    prefixPredecessors [10,5,6,10,0,8] = [[5,2,13,4,10,3],[9,15,0,9,10,7],[9,15,0,9,10,16]] ∧
    prefixPredecessors [10,5,6,10,0,17] = [[5,2,13,4,10,8]] ∧
    prefixPredecessors [10,5,6,10,9,17] = [[5,2,13,4,9,18],[5,2,13,4,14,18]] ∧
    prefixPredecessors [10,5,15,1,0,8] = [] ∧
    prefixPredecessors [10,5,15,1,0,17] = [] ∧
    prefixPredecessors [10,5,15,10,0,8] = [[5,2,17,14,9,13]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows01.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows01.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows01.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows01.rows_03

end Actual196C2BOneTerminalAOneSavedRows01
