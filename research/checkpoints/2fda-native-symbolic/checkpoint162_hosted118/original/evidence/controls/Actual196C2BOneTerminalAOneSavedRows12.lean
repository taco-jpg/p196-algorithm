import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets 20,21.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows12

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,5,14,0,10,0] = [] ∧
    prefixPredecessors [2,8,16,16,16,10] = [[1,4,8,8,8,5]] ∧
    prefixPredecessors [9,3,1,4,0,12] = [[4,11,10,1,10,5]] ∧
    prefixPredecessors [9,3,1,4,0,17] = [[4,11,10,1,10,8]] ∧
    prefixPredecessors [9,3,1,4,5,2] = [[4,11,10,1,12,10]] ∧
    prefixPredecessors [9,3,1,4,5,7] = [[4,11,10,1,12,13]] ∧
    prefixPredecessors [9,3,1,8,10,12] = [[4,11,10,3,15,5]] ∧
    prefixPredecessors [9,3,1,8,10,16] = [[4,11,10,3,15,7]] ∧
    prefixPredecessors [9,3,1,8,15,2] = [[4,11,10,3,17,10]] ∧
    prefixPredecessors [9,3,1,8,15,6] = [[4,11,10,3,17,12]] ∧
    prefixPredecessors [9,3,5,14,0,2] = [[4,11,12,6,10,0]] ∧
    prefixPredecessors [9,3,5,14,0,7] = [[4,11,12,6,10,3]] ∧
    prefixPredecessors [9,3,5,14,4,12] = [[4,11,12,6,12,5]] ∧
    prefixPredecessors [9,3,5,14,4,17] = [[4,11,12,6,12,8]] ∧
    prefixPredecessors [9,3,5,18,10,2] = [[4,11,12,8,15,0]] ∧
    prefixPredecessors [9,3,5,18,10,6] = [[4,11,12,8,15,2]] ∧
    prefixPredecessors [9,3,5,18,14,12] = [[4,11,12,8,17,5]] ∧
    prefixPredecessors [9,3,5,18,14,16] = [[4,11,12,8,17,7]] ∧
    prefixPredecessors [9,7,11,3,10,12] = [[4,13,15,1,5,6]] ∧
    prefixPredecessors [9,7,11,3,10,16] = [[4,13,15,1,5,8]] ∧
    prefixPredecessors [9,7,11,3,15,2] = [[4,13,15,1,7,11]] ∧
    prefixPredecessors [9,7,11,3,15,6] = [[4,13,15,1,7,13]] ∧
    prefixPredecessors [9,7,11,8,0,12] = [[4,13,15,3,10,5]] ∧
    prefixPredecessors [9,7,11,8,0,17] = [[4,13,15,3,10,8]] ∧
    prefixPredecessors [9,7,11,8,5,2] = [[4,13,15,3,12,10]] ∧
    prefixPredecessors [9,7,11,8,5,7] = [[4,13,15,3,12,13]] ∧
    prefixPredecessors [9,7,15,13,10,2] = [[4,13,17,6,5,1]] ∧
    prefixPredecessors [9,7,15,13,10,6] = [[4,13,17,6,5,3]] ∧
    prefixPredecessors [9,7,15,13,14,12] = [[4,13,17,6,7,6]] ∧
    prefixPredecessors [9,7,15,13,14,16] = [[4,13,17,6,7,8]] ∧
    prefixPredecessors [9,7,15,18,0,2] = [[4,13,17,8,10,0]] ∧
    prefixPredecessors [9,7,15,18,0,7] = [[4,13,17,8,10,3]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [9,7,15,18,4,12] = [[4,13,17,8,12,5]] ∧
    prefixPredecessors [9,7,15,18,4,17] = [[4,13,17,8,12,8]] ∧
    prefixPredecessors [1,6,16,10,7,0] = [] ∧
    prefixPredecessors [7,1,7,4,10,1] = [[3,10,13,1,15,0]] ∧
    prefixPredecessors [7,1,7,4,10,5] = [[3,10,13,1,15,2]] ∧
    prefixPredecessors [7,5,17,4,0,1] = [[3,12,18,1,10,0]] ∧
    prefixPredecessors [7,5,17,4,0,6] = [[3,12,18,1,10,2]] ∧
    prefixPredecessors [1,6,16,10,7,1] = [] ∧
    prefixPredecessors [7,1,7,4,10,3] = [[3,10,13,1,15,1]] ∧
    prefixPredecessors [7,1,7,4,10,7] = [[3,10,13,1,15,3]] ∧
    prefixPredecessors [7,5,17,4,0,3] = [[3,12,18,1,10,1]] ∧
    prefixPredecessors [7,5,17,4,0,8] = [[3,12,18,1,10,3]] ∧
    prefixPredecessors [2,8,16,16,16,11] = [[1,4,8,8,8,5]] ∧
    prefixPredecessors [9,3,1,4,0,13] = [[4,11,10,1,10,6]] ∧
    prefixPredecessors [9,3,1,4,5,3] = [[4,11,10,1,12,11]] ∧
    prefixPredecessors [9,3,1,8,10,17] = [[4,11,10,3,15,8]] ∧
    prefixPredecessors [9,3,1,8,15,7] = [[4,11,10,3,17,13]] ∧
    prefixPredecessors [9,3,5,14,0,3] = [[4,11,12,6,10,1]] ∧
    prefixPredecessors [9,3,5,14,4,13] = [[4,11,12,6,12,6]] ∧
    prefixPredecessors [9,3,5,18,10,7] = [[4,11,12,8,15,3]] ∧
    prefixPredecessors [9,3,5,18,14,17] = [[4,11,12,8,17,8]] ∧
    prefixPredecessors [18,15,2,8,1,6] = [[9,7,11,3,10,12]] ∧
    prefixPredecessors [18,15,2,8,1,15] = [[9,7,11,3,10,17]] ∧
    prefixPredecessors [18,15,2,8,10,6] = [[9,7,11,3,15,2]] ∧
    prefixPredecessors [18,15,2,8,10,15] = [[9,7,11,3,15,7]] ∧
    prefixPredecessors [18,15,2,17,1,6] = [[9,7,11,8,0,13]] ∧
    prefixPredecessors [18,15,2,17,1,15] = [[9,7,11,8,0,17]] ∧
    prefixPredecessors [18,15,2,17,10,6] = [[9,7,11,8,5,3]] ∧
    prefixPredecessors [18,15,2,17,10,15] = [[9,7,11,8,5,7]] ∧
    prefixPredecessors [18,15,11,8,1,6] = [[9,7,15,13,10,2]] ∧
    prefixPredecessors [18,15,11,8,1,15] = [[9,7,15,13,10,7]] ∧
    prefixPredecessors [18,15,11,8,10,6] = [[9,7,15,13,14,12]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [1,4,8,8,8,5] = [[10,3,5,3,5,0],[10,3,5,3,14,0],[10,3,5,3,14,9],[10,3,5,12,5,0],[10,3,5,12,14,0],[10,3,5,12,14,9],[10,3,14,3,5,0],[10,3,14,3,14,0],[10,3,14,3,14,9],[10,3,14,12,5,0],[10,3,14,12,14,0],[10,3,14,12,14,9],[10,12,5,3,5,0],[10,12,5,3,14,0],[10,12,5,3,14,9],[10,12,5,12,5,0],[10,12,5,12,14,0],[10,12,5,12,14,9],[10,12,14,3,5,0],[10,12,14,3,14,0],[10,12,14,3,14,9],[10,12,14,12,5,0],[10,12,14,12,14,0],[10,12,14,12,14,9]] ∧
    prefixPredecessors [4,11,10,1,10,5] = [[2,5,15,0,5,2]] ∧
    prefixPredecessors [4,11,10,1,10,8] = [[2,5,15,0,5,4]] ∧
    prefixPredecessors [4,11,10,1,12,10] = [[2,5,15,0,6,5]] ∧
    prefixPredecessors [4,11,10,1,12,13] = [[2,5,15,0,6,6]] ∧
    prefixPredecessors [4,11,10,3,15,5] = [[2,5,15,1,7,12]] ∧
    prefixPredecessors [4,11,10,3,15,7] = [[2,5,15,1,7,13]] ∧
    prefixPredecessors [4,11,10,3,17,10] = [[2,5,15,1,8,15]] ∧
    prefixPredecessors [4,11,10,3,17,12] = [[2,5,15,1,8,16]] ∧
    prefixPredecessors [4,11,12,6,10,0] = [] ∧
    prefixPredecessors [4,11,12,6,10,3] = [[2,5,16,2,15,1]] ∧
    prefixPredecessors [4,11,12,6,12,5] = [[2,5,16,2,16,2]] ∧
    prefixPredecessors [4,11,12,6,12,8] = [[2,5,16,2,16,3]] ∧
    prefixPredecessors [4,11,12,8,15,0] = [[2,5,16,3,17,9]] ∧
    prefixPredecessors [4,11,12,8,15,2] = [[2,5,16,3,17,10]] ∧
    prefixPredecessors [4,11,12,8,17,5] = [[2,5,16,3,18,12]] ∧
    prefixPredecessors [4,11,12,8,17,7] = [[2,5,16,3,18,13]] ∧
    prefixPredecessors [4,13,15,1,5,6] = [[2,6,17,10,2,3]] ∧
    prefixPredecessors [4,13,15,1,5,8] = [[2,6,17,10,2,4]] ∧
    prefixPredecessors [4,13,15,1,7,11] = [[2,6,17,10,3,5]] ∧
    prefixPredecessors [4,13,15,1,7,13] = [[2,6,17,10,3,6]] ∧
    prefixPredecessors [4,13,15,3,10,5] = [[2,6,17,11,4,12]] ∧
    prefixPredecessors [4,13,15,3,10,8] = [[2,6,17,11,4,14]] ∧
    prefixPredecessors [4,13,15,3,12,10] = [[2,6,17,11,5,15]] ∧
    prefixPredecessors [4,13,15,3,12,13] = [[2,6,17,11,5,16]] ∧
    prefixPredecessors [4,13,17,6,5,1] = [[2,6,18,12,12,0]] ∧
    prefixPredecessors [4,13,17,6,5,3] = [[2,6,18,12,12,1]] ∧
    prefixPredecessors [4,13,17,6,7,6] = [[2,6,18,12,13,2]] ∧
    prefixPredecessors [4,13,17,6,7,8] = [[2,6,18,12,13,3]] ∧
    prefixPredecessors [4,13,17,8,10,0] = [[2,6,18,13,14,9],[13,18,8,0,9,10],[13,18,17,0,9,10]] ∧
    prefixPredecessors [4,13,17,8,10,3] = [[2,6,18,13,14,11],[13,18,8,0,9,13],[13,18,17,0,9,13]] ∧
    prefixPredecessors [4,13,17,8,12,5] = [[2,6,18,13,15,12]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [4,13,17,8,12,8] = [[2,6,18,13,15,13]] ∧
    prefixPredecessors [3,10,13,1,15,0] = [[1,15,6,0,17,9]] ∧
    prefixPredecessors [3,10,13,1,15,2] = [[1,15,6,0,17,10]] ∧
    prefixPredecessors [3,12,18,1,10,0] = [[1,16,8,10,14,9]] ∧
    prefixPredecessors [3,12,18,1,10,2] = [[1,16,8,10,14,10]] ∧
    prefixPredecessors [3,10,13,1,15,1] = [[1,15,6,0,17,10]] ∧
    prefixPredecessors [3,10,13,1,15,3] = [[1,15,6,0,17,11]] ∧
    prefixPredecessors [3,12,18,1,10,1] = [[1,16,8,10,14,10]] ∧
    prefixPredecessors [3,12,18,1,10,3] = [[1,16,8,10,14,11]] ∧
    prefixPredecessors [4,11,10,1,10,6] = [[2,5,15,0,5,3]] ∧
    prefixPredecessors [4,11,10,1,12,11] = [[2,5,15,0,6,5]] ∧
    prefixPredecessors [4,11,10,3,15,8] = [[2,5,15,1,7,14]] ∧
    prefixPredecessors [4,11,10,3,17,13] = [[2,5,15,1,8,16]] ∧
    prefixPredecessors [4,11,12,6,10,1] = [[2,5,16,2,15,0]] ∧
    prefixPredecessors [4,11,12,6,12,6] = [[2,5,16,2,16,2]] ∧
    prefixPredecessors [4,11,12,8,15,3] = [[2,5,16,3,17,11]] ∧
    prefixPredecessors [4,11,12,8,17,8] = [[2,5,16,3,18,13]] ∧
    prefixPredecessors [9,7,11,3,10,17] = [[4,13,15,1,5,8]] ∧
    prefixPredecessors [9,7,11,3,15,7] = [[4,13,15,1,7,13]] ∧
    prefixPredecessors [9,7,11,8,0,13] = [[4,13,15,3,10,6]] ∧
    prefixPredecessors [9,7,11,8,5,3] = [[4,13,15,3,12,11]] ∧
    prefixPredecessors [9,7,15,13,10,7] = [[4,13,17,6,5,3]] ∧
    prefixPredecessors [18,15,11,8,10,15] = [[9,7,15,13,14,17]] ∧
    prefixPredecessors [18,15,11,17,1,6] = [[9,7,15,18,0,3]] ∧
    prefixPredecessors [18,15,11,17,1,15] = [[9,7,15,18,0,7]] ∧
    prefixPredecessors [18,15,11,17,10,6] = [[9,7,15,18,4,13]] ∧
    prefixPredecessors [18,15,11,17,10,15] = [[9,7,15,18,4,17]] ∧
    prefixPredecessors [4,17,18,4,14,13] = [] ∧
    prefixPredecessors [14,2,14,9,0,8] = [[7,1,7,4,10,3]] ∧
    prefixPredecessors [14,2,14,9,0,17] = [[7,1,7,4,10,8]] ∧
    prefixPredecessors [14,11,14,9,0,8] = [[7,5,17,4,0,4]] ∧
    prefixPredecessors [14,11,14,9,0,17] = [[7,5,17,4,0,8]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows12.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows12.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows12.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows12.rows_03

end Actual196C2BOneTerminalAOneSavedRows12
