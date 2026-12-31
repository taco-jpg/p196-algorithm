import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets 17,18.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows10

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [2,10,15,15,2,12] = [[1,5,7,17,10,15]] ∧
    prefixPredecessors [2,10,15,17,7,12] = [[1,5,7,18,13,5],[11,8,7,9,17,4],[11,8,7,9,17,13],[11,17,7,9,17,4],[11,17,7,9,17,13]] ∧
    prefixPredecessors [2,10,15,17,7,9] = [[1,5,7,18,13,4],[1,5,7,18,13,9],[11,8,7,9,17,1],[11,8,7,9,17,10],[11,17,7,9,17,1],[11,17,7,9,17,10]] ∧
    prefixPredecessors [2,10,15,17,7,14] = [[1,5,7,18,13,6],[11,8,7,9,17,6],[11,8,7,9,17,15],[11,17,7,9,17,6],[11,17,7,9,17,15]] ∧
    prefixPredecessors [2,10,18,0,3,4] = [[1,5,9,0,1,12],[11,8,9,10,2,2],[11,8,9,10,2,11],[11,8,9,10,11,2],[11,8,9,10,11,11]] ∧
    prefixPredecessors [2,10,18,0,3,7] = [[1,5,9,0,1,13],[11,8,9,10,2,5],[11,8,9,10,2,14],[11,8,9,10,11,5],[11,8,9,10,11,14]] ∧
    prefixPredecessors [2,10,18,2,8,7] = [[1,5,9,1,4,3],[11,8,9,12,5,2],[11,8,9,12,5,11],[11,8,9,12,14,2],[11,8,9,12,14,11]] ∧
    prefixPredecessors [2,13,0,15,17,11] = [[1,6,10,7,8,15]] ∧
    prefixPredecessors [2,13,0,15,17,14] = [[1,6,10,7,8,17]] ∧
    prefixPredecessors [2,13,0,18,2,12] = [[1,6,10,8,11,5]] ∧
    prefixPredecessors [2,13,3,0,18,6] = [[1,6,11,9,18,12]] ∧
    prefixPredecessors [2,13,3,3,3,4] = [[1,6,11,11,1,2]] ∧
    prefixPredecessors [14,1,6,0,6,3] = [] ∧
    prefixPredecessors [14,1,6,0,6,12] = [] ∧
    prefixPredecessors [14,1,6,0,15,3] = [] ∧
    prefixPredecessors [14,1,6,0,15,12] = [] ∧
    prefixPredecessors [14,1,15,0,6,3] = [[7,0,17,9,12,11]] ∧
    prefixPredecessors [14,1,15,0,6,12] = [[7,0,17,9,12,15]] ∧
    prefixPredecessors [14,1,15,0,15,3] = [[7,0,17,9,17,1]] ∧
    prefixPredecessors [14,1,15,0,15,12] = [[7,0,17,9,17,5]] ∧
    prefixPredecessors [14,1,15,9,15,3] = [[7,0,17,14,7,1]] ∧
    prefixPredecessors [14,1,15,9,15,12] = [[7,0,17,14,7,6]] ∧
    prefixPredecessors [14,10,6,0,6,3] = [[7,5,3,0,3,1]] ∧
    prefixPredecessors [14,10,6,0,6,12] = [[7,5,3,0,3,6]] ∧
    prefixPredecessors [14,10,6,0,15,3] = [[7,5,3,0,7,11]] ∧
    prefixPredecessors [14,10,6,0,15,12] = [[7,5,3,0,7,16]] ∧
    prefixPredecessors [14,10,15,0,6,3] = [[7,5,7,10,2,11]] ∧
    prefixPredecessors [14,10,15,0,6,12] = [[7,5,7,10,2,16]] ∧
    prefixPredecessors [14,10,15,0,15,3] = [[7,5,7,10,7,1]] ∧
    prefixPredecessors [14,10,15,0,15,12] = [[7,5,7,10,7,6]] ∧
    prefixPredecessors [14,10,15,9,15,3] = [[7,5,7,9,17,11],[7,5,7,14,17,1]] ∧
    prefixPredecessors [14,10,15,9,15,12] = [[7,5,7,9,17,15],[7,5,7,14,17,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [2,13,3,3,3,7] = [[1,6,11,11,1,3]] ∧
    prefixPredecessors [14,1,6,0,6,8] = [] ∧
    prefixPredecessors [14,1,6,0,6,17] = [] ∧
    prefixPredecessors [14,1,6,0,15,8] = [] ∧
    prefixPredecessors [14,1,6,0,15,17] = [] ∧
    prefixPredecessors [14,1,15,0,6,8] = [[7,0,17,9,12,13]] ∧
    prefixPredecessors [14,1,15,0,6,17] = [[7,0,17,9,12,18]] ∧
    prefixPredecessors [14,1,15,0,15,8] = [[7,0,17,9,17,3]] ∧
    prefixPredecessors [14,1,15,0,15,17] = [[7,0,17,9,17,8]] ∧
    prefixPredecessors [14,1,15,9,15,8] = [[7,0,17,14,7,4]] ∧
    prefixPredecessors [14,1,15,9,15,17] = [[7,0,17,14,7,8]] ∧
    prefixPredecessors [14,10,6,0,6,8] = [[7,5,3,0,3,4]] ∧
    prefixPredecessors [14,10,6,0,6,17] = [[7,5,3,0,3,8]] ∧
    prefixPredecessors [14,10,6,0,15,8] = [[7,5,3,0,7,14]] ∧
    prefixPredecessors [14,10,6,0,15,17] = [[7,5,3,0,7,18]] ∧
    prefixPredecessors [14,10,15,0,6,8] = [[7,5,7,10,2,14]] ∧
    prefixPredecessors [14,10,15,0,6,17] = [[7,5,7,10,2,18]] ∧
    prefixPredecessors [14,10,15,0,15,8] = [[7,5,7,10,7,4]] ∧
    prefixPredecessors [14,10,15,0,15,17] = [[7,5,7,10,7,8]] ∧
    prefixPredecessors [14,10,15,9,15,8] = [[7,5,7,9,17,13],[7,5,7,14,17,3]] ∧
    prefixPredecessors [14,10,15,9,15,17] = [[7,5,7,9,17,18],[7,5,7,14,17,8]] ∧
    prefixPredecessors [2,10,15,15,0,5] = [[1,5,7,17,9,12]] ∧
    prefixPredecessors [2,10,15,15,2,10] = [[1,5,7,17,10,14]] ∧
    prefixPredecessors [2,10,15,17,5,4] = [[1,5,7,18,12,1]] ∧
    prefixPredecessors [2,10,18,0,1,0] = [[1,5,9,0,0,10],[11,8,9,10,0,0],[11,8,9,10,9,9]] ∧
    prefixPredecessors [2,10,18,0,3,5] = [[1,5,9,0,1,12],[11,8,9,10,2,3],[11,8,9,10,2,12],[11,8,9,10,11,3],[11,8,9,10,11,12]] ∧
    prefixPredecessors [2,10,18,2,8,4] = [[1,5,9,1,4,2],[11,8,9,12,14,9]] ∧
    prefixPredecessors [2,13,0,15,15,4] = [[1,6,10,7,7,12]] ∧
    prefixPredecessors [2,13,0,15,15,9] = [[1,6,10,7,7,9],[1,6,10,7,7,14]] ∧
    prefixPredecessors [2,13,0,18,0,5] = [[1,6,10,8,10,2]] ∧
    prefixPredecessors [2,13,0,18,2,10] = [[1,6,10,8,11,4]] ∧
    prefixPredecessors [2,13,3,0,18,4] = [[1,6,11,9,18,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [1,5,7,17,10,15] = [] ∧
    prefixPredecessors [1,5,7,18,13,5] = [] ∧
    prefixPredecessors [11,8,7,9,17,4] = [[5,14,3,4,18,11]] ∧
    prefixPredecessors [11,8,7,9,17,13] = [[5,14,3,4,18,16]] ∧
    prefixPredecessors [11,17,7,9,17,4] = [[5,18,13,4,8,12],[5,18,13,9,8,2]] ∧
    prefixPredecessors [11,17,7,9,17,13] = [[5,18,13,4,8,16],[5,18,13,9,8,6]] ∧
    prefixPredecessors [1,5,7,18,13,4] = [] ∧
    prefixPredecessors [1,5,7,18,13,9] = [] ∧
    prefixPredecessors [11,8,7,9,17,1] = [[5,14,3,4,18,10]] ∧
    prefixPredecessors [11,8,7,9,17,10] = [[5,14,3,4,18,14]] ∧
    prefixPredecessors [11,17,7,9,17,1] = [[5,18,13,4,8,10],[5,18,13,9,8,0]] ∧
    prefixPredecessors [11,17,7,9,17,10] = [[5,18,13,4,8,15],[5,18,13,9,8,5]] ∧
    prefixPredecessors [1,5,7,18,13,6] = [] ∧
    prefixPredecessors [11,8,7,9,17,6] = [[5,14,3,4,18,12]] ∧
    prefixPredecessors [11,8,7,9,17,15] = [[5,14,3,4,18,17]] ∧
    prefixPredecessors [11,17,7,9,17,6] = [[5,18,13,4,8,13],[5,18,13,9,8,3]] ∧
    prefixPredecessors [11,17,7,9,17,15] = [[5,18,13,4,8,17],[5,18,13,9,8,7]] ∧
    prefixPredecessors [1,5,9,0,1,12] = [] ∧
    prefixPredecessors [11,8,9,10,2,2] = [[5,14,4,5,1,1],[5,14,9,4,11,0]] ∧
    prefixPredecessors [11,8,9,10,2,11] = [[5,14,4,5,1,5],[5,14,9,4,11,5]] ∧
    prefixPredecessors [11,8,9,10,11,2] = [[5,14,4,5,5,11],[5,14,9,4,15,10]] ∧
    prefixPredecessors [11,8,9,10,11,11] = [[5,14,4,5,5,15],[5,14,9,4,15,15]] ∧
    prefixPredecessors [1,5,9,0,1,13] = [] ∧
    prefixPredecessors [11,8,9,10,2,5] = [[5,14,4,5,1,2],[5,14,9,4,11,2]] ∧
    prefixPredecessors [11,8,9,10,2,14] = [[5,14,4,5,1,7],[5,14,9,4,11,6]] ∧
    prefixPredecessors [11,8,9,10,11,5] = [[5,14,4,5,5,12],[5,14,9,4,15,12]] ∧
    prefixPredecessors [11,8,9,10,11,14] = [[5,14,4,5,5,17],[5,14,9,4,15,16]] ∧
    prefixPredecessors [1,5,9,1,4,3] = [] ∧
    prefixPredecessors [11,8,9,12,5,2] = [[5,14,4,6,2,11],[5,14,9,5,12,10]] ∧
    prefixPredecessors [11,8,9,12,5,11] = [[5,14,4,6,2,15],[5,14,9,5,12,15]] ∧
    prefixPredecessors [11,8,9,12,14,2] = [[5,14,4,6,7,1],[5,14,9,5,17,0]] ∧
    prefixPredecessors [11,8,9,12,14,11] = [[5,14,4,6,7,5],[5,14,9,5,17,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [1,6,10,7,8,15] = [[10,5,5,2,6,9],[10,5,5,2,6,18],[10,5,5,2,15,18],[10,5,5,11,6,9],[10,5,5,11,6,18],[10,5,5,11,15,18],[10,5,14,2,6,9],[10,5,14,2,6,18],[10,5,14,2,15,18],[10,5,14,11,6,9],[10,5,14,11,6,18],[10,5,14,11,15,18],[10,14,5,2,6,9],[10,14,5,2,6,18],[10,14,5,2,15,18],[10,14,5,11,6,9],[10,14,5,11,6,18],[10,14,5,11,15,18],[10,14,14,2,6,9],[10,14,14,2,6,18],[10,14,14,2,15,18],[10,14,14,11,6,9],[10,14,14,11,6,18],[10,14,14,11,15,18]] ∧
    prefixPredecessors [1,6,10,7,8,17] = [] ∧
    prefixPredecessors [1,6,10,8,11,5] = [] ∧
    prefixPredecessors [1,6,11,9,18,12] = [] ∧
    prefixPredecessors [1,6,11,11,1,2] = [] ∧
    prefixPredecessors [7,0,17,9,12,11] = [[3,10,8,4,16,5]] ∧
    prefixPredecessors [7,0,17,9,12,15] = [[3,10,8,4,16,7]] ∧
    prefixPredecessors [7,0,17,9,17,1] = [[3,10,8,4,18,10]] ∧
    prefixPredecessors [7,0,17,9,17,5] = [[3,10,8,4,18,12]] ∧
    prefixPredecessors [7,0,17,14,7,1] = [[3,10,8,7,3,10]] ∧
    prefixPredecessors [7,0,17,14,7,6] = [[3,10,8,7,3,13]] ∧
    prefixPredecessors [7,5,3,0,3,1] = [] ∧
    prefixPredecessors [7,5,3,0,3,6] = [] ∧
    prefixPredecessors [7,5,3,0,7,11] = [] ∧
    prefixPredecessors [7,5,3,0,7,16] = [] ∧
    prefixPredecessors [7,5,7,10,2,11] = [[3,12,13,4,11,5]] ∧
    prefixPredecessors [7,5,7,10,2,16] = [[3,12,13,4,11,7]] ∧
    prefixPredecessors [7,5,7,10,7,1] = [[3,12,13,4,13,10]] ∧
    prefixPredecessors [7,5,7,10,7,6] = [[3,12,13,4,13,12]] ∧
    prefixPredecessors [7,5,7,9,17,11] = [[3,12,13,4,8,15],[3,12,13,9,8,5]] ∧
    prefixPredecessors [7,5,7,14,17,1] = [[3,12,13,6,18,10]] ∧
    prefixPredecessors [7,5,7,9,17,15] = [[3,12,13,4,8,17],[3,12,13,9,8,7]] ∧
    prefixPredecessors [7,5,7,14,17,5] = [[3,12,13,6,18,12]] ∧
    prefixPredecessors [1,6,11,11,1,3] = [] ∧
    prefixPredecessors [7,0,17,9,12,13] = [[3,10,8,4,16,6]] ∧
    prefixPredecessors [7,0,17,9,12,18] = [[3,10,8,4,16,8]] ∧
    prefixPredecessors [7,0,17,9,17,3] = [[3,10,8,4,18,11]] ∧
    prefixPredecessors [7,0,17,9,17,8] = [[3,10,8,4,18,13]] ∧
    prefixPredecessors [7,0,17,14,7,4] = [[3,10,8,7,3,12]] ∧
    prefixPredecessors [7,0,17,14,7,8] = [[3,10,8,7,3,14]] ∧
    prefixPredecessors [7,5,3,0,3,4] = [] ∧
    prefixPredecessors [7,5,3,0,3,8] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows10.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows10.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows10.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows10.rows_03

end Actual196C2BOneTerminalAOneSavedRows10
