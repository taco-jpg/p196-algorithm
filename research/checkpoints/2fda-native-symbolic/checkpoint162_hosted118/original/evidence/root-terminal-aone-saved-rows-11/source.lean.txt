import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets 19.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows11

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [2,11,8,2,0,1] = [[1,5,14,0,10,0]] ∧
    prefixPredecessors [4,17,13,14,14,2] = [[2,8,16,16,16,10]] ∧
    prefixPredecessors [18,6,2,8,1,5] = [[9,3,1,4,0,12]] ∧
    prefixPredecessors [18,6,2,8,1,14] = [[9,3,1,4,0,17]] ∧
    prefixPredecessors [18,6,2,8,10,5] = [[9,3,1,4,5,2]] ∧
    prefixPredecessors [18,6,2,8,10,14] = [[9,3,1,4,5,7]] ∧
    prefixPredecessors [18,6,2,17,1,5] = [[9,3,1,8,10,12]] ∧
    prefixPredecessors [18,6,2,17,1,14] = [[9,3,1,8,10,16]] ∧
    prefixPredecessors [18,6,2,17,10,5] = [[9,3,1,8,15,2]] ∧
    prefixPredecessors [18,6,2,17,10,14] = [[9,3,1,8,15,6]] ∧
    prefixPredecessors [18,6,11,8,1,5] = [[9,3,5,14,0,2]] ∧
    prefixPredecessors [18,6,11,8,1,14] = [[9,3,5,14,0,7]] ∧
    prefixPredecessors [18,6,11,8,10,5] = [[9,3,5,14,4,12]] ∧
    prefixPredecessors [18,6,11,8,10,14] = [[9,3,5,14,4,17]] ∧
    prefixPredecessors [18,6,11,17,1,5] = [[9,3,5,18,10,2]] ∧
    prefixPredecessors [18,6,11,17,1,14] = [[9,3,5,18,10,6]] ∧
    prefixPredecessors [18,6,11,17,10,5] = [[9,3,5,18,14,12]] ∧
    prefixPredecessors [18,6,11,17,10,14] = [[9,3,5,18,14,16]] ∧
    prefixPredecessors [18,15,2,8,1,5] = [[9,7,11,3,10,12]] ∧
    prefixPredecessors [18,15,2,8,1,14] = [[9,7,11,3,10,16]] ∧
    prefixPredecessors [18,15,2,8,10,5] = [[9,7,11,3,15,2]] ∧
    prefixPredecessors [18,15,2,8,10,14] = [[9,7,11,3,15,6]] ∧
    prefixPredecessors [18,15,2,17,1,5] = [[9,7,11,8,0,12]] ∧
    prefixPredecessors [18,15,2,17,1,14] = [[9,7,11,8,0,17]] ∧
    prefixPredecessors [18,15,2,17,10,5] = [[9,7,11,8,5,2]] ∧
    prefixPredecessors [18,15,2,17,10,14] = [[9,7,11,8,5,7]] ∧
    prefixPredecessors [18,15,11,8,1,5] = [[9,7,15,13,10,2]] ∧
    prefixPredecessors [18,15,11,8,1,14] = [[9,7,15,13,10,6]] ∧
    prefixPredecessors [18,15,11,8,10,5] = [[9,7,15,13,14,12]] ∧
    prefixPredecessors [18,15,11,8,10,14] = [[9,7,15,13,14,16]] ∧
    prefixPredecessors [18,15,11,17,1,5] = [[9,7,15,18,0,2]] ∧
    prefixPredecessors [18,15,11,17,1,14] = [[9,7,15,18,0,7]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [18,15,11,17,10,5] = [[9,7,15,18,4,12]] ∧
    prefixPredecessors [18,15,11,17,10,14] = [[9,7,15,18,4,17]] ∧
    prefixPredecessors [4,17,18,4,9,13] = [] ∧
    prefixPredecessors [4,17,18,4,14,12] = [] ∧
    prefixPredecessors [2,13,13,1,15,1] = [[1,6,16,10,7,0]] ∧
    prefixPredecessors [14,2,14,9,0,3] = [[7,1,7,4,10,1]] ∧
    prefixPredecessors [14,2,14,9,0,12] = [[7,1,7,4,10,5]] ∧
    prefixPredecessors [14,11,14,9,0,3] = [[7,5,17,4,0,1]] ∧
    prefixPredecessors [14,11,14,9,0,12] = [[7,5,17,4,0,6]] ∧
    prefixPredecessors [2,13,13,1,15,3] = [[1,6,16,10,7,1]] ∧
    prefixPredecessors [14,2,14,9,0,7] = [[7,1,7,4,10,3]] ∧
    prefixPredecessors [14,2,14,9,0,16] = [[7,1,7,4,10,7]] ∧
    prefixPredecessors [14,11,14,9,0,7] = [[7,5,17,4,0,3]] ∧
    prefixPredecessors [14,11,14,9,0,16] = [[7,5,17,4,0,8]] ∧
    prefixPredecessors [2,11,8,2,0,2] = [[1,5,14,0,10,0]] ∧
    prefixPredecessors [4,17,13,14,14,3] = [[2,8,16,16,16,11]] ∧
    prefixPredecessors [18,6,2,8,1,6] = [[9,3,1,4,0,13]] ∧
    prefixPredecessors [18,6,2,8,1,15] = [[9,3,1,4,0,17]] ∧
    prefixPredecessors [18,6,2,8,10,6] = [[9,3,1,4,5,3]] ∧
    prefixPredecessors [18,6,2,8,10,15] = [[9,3,1,4,5,7]] ∧
    prefixPredecessors [18,6,2,17,1,6] = [[9,3,1,8,10,12]] ∧
    prefixPredecessors [18,6,2,17,1,15] = [[9,3,1,8,10,17]] ∧
    prefixPredecessors [18,6,2,17,10,6] = [[9,3,1,8,15,2]] ∧
    prefixPredecessors [18,6,2,17,10,15] = [[9,3,1,8,15,7]] ∧
    prefixPredecessors [18,6,11,8,1,6] = [[9,3,5,14,0,3]] ∧
    prefixPredecessors [18,6,11,8,1,15] = [[9,3,5,14,0,7]] ∧
    prefixPredecessors [18,6,11,8,10,6] = [[9,3,5,14,4,13]] ∧
    prefixPredecessors [18,6,11,8,10,15] = [[9,3,5,14,4,17]] ∧
    prefixPredecessors [18,6,11,17,1,6] = [[9,3,5,18,10,2]] ∧
    prefixPredecessors [18,6,11,17,1,15] = [[9,3,5,18,10,7]] ∧
    prefixPredecessors [18,6,11,17,10,6] = [[9,3,5,18,14,12]] ∧
    prefixPredecessors [18,6,11,17,10,15] = [[9,3,5,18,14,17]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows11.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows11.rows_01

end Actual196C2BOneTerminalAOneSavedRows11
