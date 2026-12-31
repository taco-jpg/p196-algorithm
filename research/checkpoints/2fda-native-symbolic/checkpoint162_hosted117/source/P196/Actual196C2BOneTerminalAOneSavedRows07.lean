import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets07–11.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows07

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [6,9,2,0,2,0] = [] ∧
    prefixPredecessors [6,9,2,0,6,10] = [] ∧
    prefixPredecessors [6,9,2,0,6,9] = [] ∧
    prefixPredecessors [6,9,2,0,6,14] = [] ∧
    prefixPredecessors [6,9,6,10,1,10] = [[3,4,13,4,10,14]] ∧
    prefixPredecessors [6,9,6,10,6,0] = [] ∧
    prefixPredecessors [6,9,6,10,6,4] = [[3,4,13,4,13,1]] ∧
    prefixPredecessors [6,9,6,9,16,9] = [[3,4,13,4,8,4],[3,4,13,9,7,9],[3,4,13,9,7,14],[15,3,3,6,9,9],[15,3,12,6,9,9],[15,12,3,6,9,9],[15,12,12,6,9,9]] ∧
    prefixPredecessors [6,9,6,9,16,14] = [[3,4,13,4,8,7],[3,4,13,9,7,17]] ∧
    prefixPredecessors [6,9,6,14,16,4] = [[3,4,13,6,18,1]] ∧
    prefixPredecessors [6,9,6,14,16,9] = [[3,4,13,6,18,4],[3,4,13,6,18,9]] ∧
    prefixPredecessors [3,4,13,4,10,14] = [[1,12,6,2,5,7]] ∧
    prefixPredecessors [3,4,13,4,13,1] = [[1,12,6,2,6,10]] ∧
    prefixPredecessors [3,4,13,4,8,4] = [[1,12,6,2,4,2]] ∧
    prefixPredecessors [3,4,13,9,7,9] = [[1,12,6,4,13,14]] ∧
    prefixPredecessors [3,4,13,9,7,14] = [[1,12,6,4,13,16]] ∧
    prefixPredecessors [15,3,3,6,9,9] = [[7,11,11,2,9,9],[7,11,11,2,9,14],[7,11,11,2,14,14]] ∧
    prefixPredecessors [15,3,12,6,9,9] = [[7,11,15,12,14,4],[7,11,15,12,14,9]] ∧
    prefixPredecessors [15,12,3,6,9,9] = [[7,16,1,3,4,9],[7,16,1,3,4,14]] ∧
    prefixPredecessors [15,12,12,6,9,9] = [[7,16,5,13,4,4],[7,16,5,13,9,4],[7,16,5,13,9,9]] ∧
    prefixPredecessors [3,4,13,4,8,7] = [[1,12,6,2,4,3]] ∧
    prefixPredecessors [3,4,13,9,7,17] = [[1,12,6,4,13,18]] ∧
    prefixPredecessors [3,4,13,6,18,1] = [[1,12,6,3,9,0]] ∧
    prefixPredecessors [3,4,13,6,18,4] = [[1,12,6,3,9,2]] ∧
    prefixPredecessors [3,4,13,6,18,9] = [[1,12,6,3,9,4]] ∧
    prefixPredecessors [1,12,6,2,5,7] = [] ∧
    prefixPredecessors [1,12,6,2,6,10] = [] ∧
    prefixPredecessors [1,12,6,2,4,2] = [] ∧
    prefixPredecessors [1,12,6,4,13,14] = [] ∧
    prefixPredecessors [1,12,6,4,13,16] = [] ∧
    prefixPredecessors [7,11,11,2,9,9] = [[3,15,15,0,9,9],[3,15,15,0,9,14],[3,15,15,0,14,14]] ∧
    prefixPredecessors [7,11,11,2,9,14] = [[3,15,15,0,9,17],[3,15,15,0,14,16]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [7,11,11,2,14,14] = [[3,15,15,0,17,6]] ∧
    prefixPredecessors [7,11,15,12,14,4] = [[3,15,17,5,17,1]] ∧
    prefixPredecessors [7,11,15,12,14,9] = [[3,15,17,5,17,4],[3,15,17,5,17,9]] ∧
    prefixPredecessors [7,16,1,3,4,9] = [[3,18,0,1,12,4],[3,18,0,1,12,9]] ∧
    prefixPredecessors [7,16,1,3,4,14] = [[3,18,0,1,12,6]] ∧
    prefixPredecessors [7,16,5,13,4,4] = [[3,18,2,6,12,1]] ∧
    prefixPredecessors [7,16,5,13,9,4] = [[3,18,2,6,9,12],[3,18,2,6,14,11]] ∧
    prefixPredecessors [7,16,5,13,9,9] = [[3,18,2,6,9,9],[3,18,2,6,9,14],[3,18,2,6,14,14]] ∧
    prefixPredecessors [1,12,6,2,4,3] = [] ∧
    prefixPredecessors [1,12,6,4,13,18] = [] ∧
    prefixPredecessors [1,12,6,3,9,0] = [] ∧
    prefixPredecessors [1,12,6,3,9,2] = [] ∧
    prefixPredecessors [1,12,6,3,9,4] = [] ∧
    prefixPredecessors [3,15,15,0,9,9] = [] ∧
    prefixPredecessors [3,15,15,0,9,14] = [] ∧
    prefixPredecessors [3,15,15,0,14,14] = [] ∧
    prefixPredecessors [3,15,15,0,9,17] = [] ∧
    prefixPredecessors [3,15,15,0,14,16] = [] ∧
    prefixPredecessors [3,15,15,0,17,6] = [] ∧
    prefixPredecessors [3,15,17,5,17,1] = [[1,17,18,2,8,10]] ∧
    prefixPredecessors [3,15,17,5,17,4] = [[1,17,18,2,8,12]] ∧
    prefixPredecessors [3,15,17,5,17,9] = [[1,17,18,2,8,9],[1,17,18,2,8,14]] ∧
    prefixPredecessors [3,18,0,1,12,4] = [] ∧
    prefixPredecessors [3,18,0,1,12,9] = [] ∧
    prefixPredecessors [3,18,0,1,12,6] = [] ∧
    prefixPredecessors [3,18,2,6,12,1] = [] ∧
    prefixPredecessors [3,18,2,6,9,12] = [] ∧
    prefixPredecessors [3,18,2,6,14,11] = [] ∧
    prefixPredecessors [3,18,2,6,9,9] = [] ∧
    prefixPredecessors [3,18,2,6,9,14] = [] ∧
    prefixPredecessors [3,18,2,6,14,14] = [] ∧
    prefixPredecessors [1,17,18,2,8,10] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [1,17,18,2,8,12] = [] ∧
    prefixPredecessors [1,17,18,2,8,9] = [] ∧
    prefixPredecessors [1,17,18,2,8,14] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows07.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows07.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows07.rows_02

end Actual196C2BOneTerminalAOneSavedRows07
