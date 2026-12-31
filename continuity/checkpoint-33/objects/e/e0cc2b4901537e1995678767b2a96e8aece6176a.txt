import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets12–15.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows08

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [2,11,8,2,0,7] = [[1,5,14,0,10,3]] ∧
    prefixPredecessors [2,11,8,4,10,1] = [[1,5,14,1,15,0]] ∧
    prefixPredecessors [4,17,13,14,9,13] = [[2,8,16,16,14,6]] ∧
    prefixPredecessors [4,17,13,14,9,18] = [[2,8,16,16,14,8]] ∧
    prefixPredecessors [4,17,13,14,14,8] = [[2,8,16,16,16,13]] ∧
    prefixPredecessors [4,17,18,0,0,4] = [] ∧
    prefixPredecessors [4,17,18,0,0,8] = [] ∧
    prefixPredecessors [4,17,18,4,10,3] = [] ∧
    prefixPredecessors [4,17,18,4,10,8] = [] ∧
    prefixPredecessors [4,17,18,4,9,18] = [] ∧
    prefixPredecessors [4,17,18,4,14,18] = [] ∧
    prefixPredecessors [2,11,8,2,0,9] = [[1,5,14,0,10,4],[1,5,14,0,10,9]] ∧
    prefixPredecessors [2,11,8,4,10,3] = [[1,5,14,1,15,1]] ∧
    prefixPredecessors [2,13,13,1,15,6] = [[1,6,16,10,7,3]] ∧
    prefixPredecessors [2,13,13,1,15,8] = [[1,6,16,10,7,4]] ∧
    prefixPredecessors [2,11,8,2,0,4] = [[1,5,14,0,10,1]] ∧
    prefixPredecessors [4,17,13,14,9,14] = [[2,8,16,16,14,6]] ∧
    prefixPredecessors [4,17,18,0,0,9] = [] ∧
    prefixPredecessors [4,17,18,4,10,4] = [] ∧
    prefixPredecessors [4,17,18,4,10,9] = [] ∧
    prefixPredecessors [2,11,8,4,10,4] = [[1,5,14,1,15,1]] ∧
    prefixPredecessors [2,11,8,4,10,9] = [[1,5,14,1,15,4],[1,5,14,1,15,9]] ∧
    prefixPredecessors [1,5,14,0,10,3] = [] ∧
    prefixPredecessors [1,5,14,1,15,0] = [] ∧
    prefixPredecessors [2,8,16,16,14,6] = [[1,4,8,8,7,3]] ∧
    prefixPredecessors [2,8,16,16,14,8] = [[1,4,8,8,7,4]] ∧
    prefixPredecessors [2,8,16,16,16,13] = [[1,4,8,8,8,6]] ∧
    prefixPredecessors [1,5,14,0,10,4] = [] ∧
    prefixPredecessors [1,5,14,0,10,9] = [[10,4,9,10,18,0],[10,4,9,10,18,9]] ∧
    prefixPredecessors [1,5,14,1,15,1] = [] ∧
    prefixPredecessors [1,6,16,10,7,3] = [] ∧
    prefixPredecessors [1,6,16,10,7,4] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [1,5,14,0,10,1] = [] ∧
    prefixPredecessors [1,5,14,1,15,4] = [] ∧
    prefixPredecessors [1,5,14,1,15,9] = [] ∧
    prefixPredecessors [1,4,8,8,7,3] = [[10,3,5,3,13,9],[10,3,5,12,13,9],[10,3,14,3,13,9],[10,3,14,12,13,9],[10,12,5,3,13,9],[10,12,5,12,13,9],[10,12,14,3,13,9],[10,12,14,12,13,9]] ∧
    prefixPredecessors [1,4,8,8,7,4] = [[10,3,5,3,4,0],[10,3,5,3,13,0],[10,3,5,3,13,9],[10,3,5,12,4,0],[10,3,5,12,13,0],[10,3,5,12,13,9],[10,3,14,3,4,0],[10,3,14,3,13,0],[10,3,14,3,13,9],[10,3,14,12,4,0],[10,3,14,12,13,0],[10,3,14,12,13,9],[10,12,5,3,4,0],[10,12,5,3,13,0],[10,12,5,3,13,9],[10,12,5,12,4,0],[10,12,5,12,13,0],[10,12,5,12,13,9],[10,12,14,3,4,0],[10,12,14,3,13,0],[10,12,14,3,13,9],[10,12,14,12,4,0],[10,12,14,12,13,0],[10,12,14,12,13,9]] ∧
    prefixPredecessors [1,4,8,8,8,6] = [[10,3,5,3,5,1],[10,3,5,3,5,10],[10,3,5,3,14,1],[10,3,5,3,14,10],[10,3,5,12,5,1],[10,3,5,12,5,10],[10,3,5,12,14,1],[10,3,5,12,14,10],[10,3,14,3,5,1],[10,3,14,3,5,10],[10,3,14,3,14,1],[10,3,14,3,14,10],[10,3,14,12,5,1],[10,3,14,12,5,10],[10,3,14,12,14,1],[10,3,14,12,14,10],[10,12,5,3,5,1],[10,12,5,3,5,10],[10,12,5,3,14,1],[10,12,5,3,14,10],[10,12,5,12,5,1],[10,12,5,12,5,10],[10,12,5,12,14,1],[10,12,5,12,14,10],[10,12,14,3,5,1],[10,12,14,3,5,10],[10,12,14,3,14,1],[10,12,14,3,14,10],[10,12,14,12,5,1],[10,12,14,12,5,10],[10,12,14,12,14,1],[10,12,14,12,14,10]] ∧
    prefixPredecessors [10,4,9,10,18,0] = [[5,2,4,15,8,10]] ∧
    prefixPredecessors [10,4,9,10,18,9] = [[5,2,4,15,8,9],[5,2,4,15,8,14]] ∧
    prefixPredecessors [10,3,5,3,13,9] = [[5,1,12,11,6,4]] ∧
    prefixPredecessors [10,3,5,12,13,9] = [[5,1,12,15,16,4],[5,1,12,15,16,9]] ∧
    prefixPredecessors [10,3,14,3,13,9] = [[5,1,17,1,6,9],[5,1,17,1,6,14]] ∧
    prefixPredecessors [10,3,14,12,13,9] = [[5,1,17,5,16,14]] ∧
    prefixPredecessors [10,12,5,3,13,9] = [[5,6,2,11,16,4],[5,6,2,11,16,9]] ∧
    prefixPredecessors [10,12,5,12,13,9] = [[5,6,2,16,6,4]] ∧
    prefixPredecessors [10,12,14,3,13,9] = [[5,6,7,1,16,14]] ∧
    prefixPredecessors [10,12,14,12,13,9] = [[5,6,7,6,6,9],[5,6,7,6,6,14]] ∧
    prefixPredecessors [10,3,5,3,4,0] = [[5,1,12,11,1,10]] ∧
    prefixPredecessors [10,3,5,3,13,0] = [[5,1,12,11,6,0]] ∧
    prefixPredecessors [10,3,5,12,4,0] = [[5,1,12,15,11,9]] ∧
    prefixPredecessors [10,3,5,12,13,0] = [] ∧
    prefixPredecessors [10,3,14,3,4,0] = [[5,1,17,1,2,0]] ∧
    prefixPredecessors [10,3,14,3,13,0] = [[5,1,17,1,6,10]] ∧
    prefixPredecessors [10,3,14,12,4,0] = [] ∧
    prefixPredecessors [10,3,14,12,13,0] = [[5,1,17,5,16,9]] ∧
    prefixPredecessors [10,12,5,3,4,0] = [[5,6,2,11,11,9]] ∧
    prefixPredecessors [10,12,5,3,13,0] = [] ∧
    prefixPredecessors [10,12,5,12,4,0] = [[5,6,2,16,1,10]] ∧
    prefixPredecessors [10,12,5,12,13,0] = [[5,6,2,16,6,0]] ∧
    prefixPredecessors [10,12,14,3,4,0] = [] ∧
    prefixPredecessors [10,12,14,3,13,0] = [[5,6,7,1,16,9]] ∧
    prefixPredecessors [10,12,14,12,4,0] = [[5,6,7,6,2,0]] ∧
    prefixPredecessors [10,12,14,12,13,0] = [[5,6,7,6,6,10]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [10,3,5,3,5,1] = [[5,1,12,11,2,0]] ∧
    prefixPredecessors [10,3,5,3,5,10] = [[5,1,12,11,2,5],[9,13,1,2,3,7],[9,13,1,2,3,16],[9,13,1,2,12,7],[9,13,1,2,12,16],[9,13,1,11,3,7],[9,13,1,11,3,16],[9,13,1,11,12,7],[9,13,1,11,12,16],[9,13,10,2,3,7],[9,13,10,2,3,16],[9,13,10,2,12,7],[9,13,10,2,12,16],[9,13,10,11,3,7],[9,13,10,11,3,16],[9,13,10,11,12,7],[9,13,10,11,12,16]] ∧
    prefixPredecessors [10,3,5,3,14,1] = [[5,1,12,11,6,10]] ∧
    prefixPredecessors [10,3,5,3,14,10] = [[5,1,12,11,6,15]] ∧
    prefixPredecessors [10,3,5,12,5,1] = [[5,1,12,15,12,0]] ∧
    prefixPredecessors [10,3,5,12,5,10] = [[5,1,12,15,12,4]] ∧
    prefixPredecessors [10,3,5,12,14,1] = [[5,1,12,15,16,10]] ∧
    prefixPredecessors [10,3,5,12,14,10] = [[5,1,12,15,16,14]] ∧
    prefixPredecessors [10,3,14,3,5,1] = [[5,1,17,1,2,10]] ∧
    prefixPredecessors [10,3,14,3,5,10] = [[5,1,17,1,2,15]] ∧
    prefixPredecessors [10,3,14,3,14,1] = [[5,1,17,1,7,0]] ∧
    prefixPredecessors [10,3,14,3,14,10] = [[5,1,17,1,7,5]] ∧
    prefixPredecessors [10,3,14,12,5,1] = [[5,1,17,5,12,10]] ∧
    prefixPredecessors [10,3,14,12,5,10] = [[5,1,17,5,12,14]] ∧
    prefixPredecessors [10,3,14,12,14,1] = [[5,1,17,5,17,0]] ∧
    prefixPredecessors [10,3,14,12,14,10] = [[5,1,17,5,17,4]] ∧
    prefixPredecessors [10,12,5,3,5,1] = [[5,6,2,11,12,0]] ∧
    prefixPredecessors [10,12,5,3,5,10] = [[5,6,2,11,12,4]] ∧
    prefixPredecessors [10,12,5,3,14,1] = [[5,6,2,11,16,10]] ∧
    prefixPredecessors [10,12,5,3,14,10] = [[5,6,2,11,16,14]] ∧
    prefixPredecessors [10,12,5,12,5,1] = [[5,6,2,16,2,0]] ∧
    prefixPredecessors [10,12,5,12,5,10] = [[5,6,2,16,2,5]] ∧
    prefixPredecessors [10,12,5,12,14,1] = [[5,6,2,16,6,10]] ∧
    prefixPredecessors [10,12,5,12,14,10] = [[5,6,2,16,6,15]] ∧
    prefixPredecessors [10,12,14,3,5,1] = [[5,6,7,1,12,10]] ∧
    prefixPredecessors [10,12,14,3,5,10] = [[5,6,7,1,12,14]] ∧
    prefixPredecessors [10,12,14,3,14,1] = [[5,6,7,1,17,0]] ∧
    prefixPredecessors [10,12,14,3,14,10] = [[5,6,7,1,17,4]] ∧
    prefixPredecessors [10,12,14,12,5,1] = [[5,6,7,6,2,10]] ∧
    prefixPredecessors [10,12,14,12,5,10] = [[5,6,7,6,2,15]] ∧
    prefixPredecessors [10,12,14,12,14,1] = [[5,6,7,6,7,0]] ∧
    prefixPredecessors [10,12,14,12,14,10] = [[5,6,7,6,7,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [5,2,4,15,8,10] = [[2,11,1,17,13,14]] ∧
    prefixPredecessors [5,2,4,15,8,9] = [[2,11,1,17,13,14]] ∧
    prefixPredecessors [5,2,4,15,8,14] = [[2,11,1,17,13,16]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows08.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows08.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows08.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows08.rows_03

end Actual196C2BOneTerminalAOneSavedRows08
