import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 sixth packet.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows06

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [5,7,3,1,17,8] = [[2,13,11,0,8,14]] ∧
    prefixPredecessors [5,7,3,6,2,9] = [[2,13,11,2,11,4],[2,13,11,2,11,9]] ∧
    prefixPredecessors [5,7,3,6,2,14] = [[2,13,11,2,11,6]] ∧
    prefixPredecessors [5,7,3,6,7,9] = [[2,13,11,2,13,14],[14,2,1,5,2,7],[14,2,1,5,2,16],[14,2,1,5,11,7],[14,2,1,5,11,16],[14,2,1,14,2,7],[14,2,1,14,2,16],[14,2,1,14,11,7],[14,2,1,14,11,16],[14,2,10,5,2,7],[14,2,10,5,2,16],[14,2,10,5,11,7],[14,2,10,5,11,16],[14,2,10,14,2,7],[14,2,10,14,2,16],[14,2,10,14,11,7],[14,2,10,14,11,16],[14,11,1,5,2,7],[14,11,1,5,2,16],[14,11,1,5,11,7],[14,11,1,5,11,16],[14,11,1,14,2,7],[14,11,1,14,2,16],[14,11,1,14,11,7],[14,11,1,14,11,16],[14,11,10,5,2,7],[14,11,10,5,2,16],[14,11,10,5,11,7],[14,11,10,5,11,16],[14,11,10,14,2,7],[14,11,10,14,2,16],[14,11,10,14,11,7],[14,11,10,14,11,16]] ∧
    prefixPredecessors [5,7,7,11,12,4] = [[2,13,13,5,6,2]] ∧
    prefixPredecessors [5,7,7,11,12,9] = [[2,13,13,5,6,4],[14,2,5,6,6,3],[14,2,5,6,6,12],[14,2,5,6,15,3],[14,2,5,6,15,12],[14,2,5,15,6,3],[14,2,5,15,6,12],[14,2,5,15,15,3],[14,2,5,15,15,12],[14,2,14,6,6,3],[14,2,14,6,6,12],[14,2,14,6,15,3],[14,2,14,6,15,12],[14,2,14,15,6,3],[14,2,14,15,6,12],[14,2,14,15,15,3],[14,2,14,15,15,12],[14,11,5,6,6,3],[14,11,5,6,6,12],[14,11,5,6,15,3],[14,11,5,6,15,12],[14,11,5,15,6,3],[14,11,5,15,6,12],[14,11,5,15,15,3],[14,11,5,15,15,12],[14,11,14,6,6,3],[14,11,14,6,6,12],[14,11,14,6,15,3],[14,11,14,6,15,12],[14,11,14,15,6,3],[14,11,14,15,6,12],[14,11,14,15,15,3],[14,11,14,15,15,12]] ∧
    prefixPredecessors [5,7,7,11,12,8] = [[2,13,13,5,6,4],[14,2,5,6,6,2],[14,2,5,6,6,11],[14,2,5,6,15,2],[14,2,5,6,15,11],[14,2,5,15,6,2],[14,2,5,15,6,11],[14,2,5,15,15,2],[14,2,5,15,15,11],[14,2,14,6,6,2],[14,2,14,6,6,11],[14,2,14,6,15,2],[14,2,14,6,15,11],[14,2,14,15,6,2],[14,2,14,15,6,11],[14,2,14,15,15,2],[14,2,14,15,15,11],[14,11,5,6,6,2],[14,11,5,6,6,11],[14,11,5,6,15,2],[14,11,5,6,15,11],[14,11,5,15,6,2],[14,11,5,15,6,11],[14,11,5,15,15,2],[14,11,5,15,15,11],[14,11,14,6,6,2],[14,11,14,6,6,11],[14,11,14,6,15,2],[14,11,14,6,15,11],[14,11,14,15,6,2],[14,11,14,15,6,11],[14,11,14,15,15,2],[14,11,14,15,15,11]] ∧
    prefixPredecessors [5,7,7,11,16,18] = [[2,13,13,5,8,9]] ∧
    prefixPredecessors [5,7,7,16,2,4] = [[2,13,13,7,11,1]] ∧
    prefixPredecessors [5,7,7,16,2,9] = [[2,13,13,7,11,4],[2,13,13,7,11,9]] ∧
    prefixPredecessors [1,15,2,8,10,9] = [] ∧
    prefixPredecessors [1,15,2,8,10,11] = [] ∧
    prefixPredecessors [1,15,3,12,2,17] = [] ∧
    prefixPredecessors [1,15,3,12,2,18] = [] ∧
    prefixPredecessors [1,15,3,12,4,0] = [] ∧
    prefixPredecessors [1,15,3,12,4,1] = [] ∧
    prefixPredecessors [1,15,3,12,9,0] = [] ∧
    prefixPredecessors [1,16,4,17,2,12] = [] ∧
    prefixPredecessors [1,16,4,18,7,10] = [] ∧
    prefixPredecessors [1,16,4,17,2,13] = [] ∧
    prefixPredecessors [1,16,4,18,7,11] = [] ∧
    prefixPredecessors [1,16,6,2,0,17] = [] ∧
    prefixPredecessors [1,16,6,4,10,12] = [] ∧
    prefixPredecessors [1,16,6,4,10,13] = [] ∧
    prefixPredecessors [1,16,6,2,2,0] = [] ∧
    prefixPredecessors [1,16,6,4,11,14] = [] ∧
    prefixPredecessors [1,16,6,2,2,1] = [] ∧
    prefixPredecessors [12,18,4,0,13,9] = [[6,9,2,0,6,9],[6,9,2,0,6,14]] ∧
    prefixPredecessors [12,18,13,0,13,9] = [[6,9,6,10,6,4]] ∧
    prefixPredecessors [12,18,13,9,13,9] = [[6,9,6,9,16,14],[6,9,6,14,16,4],[6,9,6,14,16,9]] ∧
    prefixPredecessors [1,16,6,4,11,16] = [] ∧
    prefixPredecessors [1,15,2,8,10,10] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [1,15,3,12,9,1] = [] ∧
    prefixPredecessors [1,16,4,17,2,14] = [] ∧
    prefixPredecessors [1,16,6,2,0,18] = [] ∧
    prefixPredecessors [1,16,6,4,11,15] = [] ∧
    prefixPredecessors [1,15,3,12,4,2] = [] ∧
    prefixPredecessors [1,16,4,17,2,9] = [] ∧
    prefixPredecessors [1,16,6,4,10,14] = [] ∧
    prefixPredecessors [1,16,6,2,2,2] = [] ∧
    prefixPredecessors [12,18,4,0,4,0] = [[6,9,2,0,2,0]] ∧
    prefixPredecessors [12,18,4,0,13,0] = [[6,9,2,0,6,10]] ∧
    prefixPredecessors [12,18,13,0,4,0] = [[6,9,6,10,1,10]] ∧
    prefixPredecessors [12,18,13,0,13,0] = [[6,9,6,10,6,0]] ∧
    prefixPredecessors [12,18,13,9,13,0] = [[6,9,6,9,16,9]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows06.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows06.rows_01

end Actual196C2BOneTerminalAOneSavedRows06
