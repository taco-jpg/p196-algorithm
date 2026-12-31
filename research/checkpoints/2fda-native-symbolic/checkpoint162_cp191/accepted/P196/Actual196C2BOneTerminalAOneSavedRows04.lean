import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 sixth packet.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows04

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [5,2,17,4,0,3] = [[2,11,8,2,0,1]] ∧
    prefixPredecessors [5,2,17,4,0,8] = [[2,11,8,2,0,4]] ∧
    prefixPredecessors [9,15,8,10,9,6] = [[4,17,13,14,14,2],[18,6,2,8,1,5],[18,6,2,8,1,14],[18,6,2,8,10,5],[18,6,2,8,10,14],[18,6,2,17,1,5],[18,6,2,17,1,14],[18,6,2,17,10,5],[18,6,2,17,10,14],[18,6,11,8,1,5],[18,6,11,8,1,14],[18,6,11,8,10,5],[18,6,11,8,10,14],[18,6,11,17,1,5],[18,6,11,17,1,14],[18,6,11,17,10,5],[18,6,11,17,10,14],[18,15,2,8,1,5],[18,15,2,8,1,14],[18,15,2,8,10,5],[18,15,2,8,10,14],[18,15,2,17,1,5],[18,15,2,17,1,14],[18,15,2,17,10,5],[18,15,2,17,10,14],[18,15,11,8,1,5],[18,15,11,8,1,14],[18,15,11,8,10,5],[18,15,11,8,10,14],[18,15,11,17,1,5],[18,15,11,17,1,14],[18,15,11,17,10,5],[18,15,11,17,10,14]] ∧
    prefixPredecessors [9,15,17,10,9,6] = [[4,17,18,4,9,13],[4,17,18,4,14,12]] ∧
    prefixPredecessors [5,7,7,4,10,3] = [[2,13,13,1,15,1],[14,2,14,9,0,3],[14,2,14,9,0,12],[14,11,14,9,0,3],[14,11,14,9,0,12]] ∧
    prefixPredecessors [5,7,7,4,10,7] = [[2,13,13,1,15,3],[14,2,14,9,0,7],[14,2,14,9,0,16],[14,11,14,9,0,7],[14,11,14,9,0,16]] ∧
    prefixPredecessors [5,2,17,4,0,4] = [[2,11,8,2,0,2]] ∧
    prefixPredecessors [9,15,8,10,9,7] = [[4,17,13,14,14,3],[18,6,2,8,1,6],[18,6,2,8,1,15],[18,6,2,8,10,6],[18,6,2,8,10,15],[18,6,2,17,1,6],[18,6,2,17,1,15],[18,6,2,17,10,6],[18,6,2,17,10,15],[18,6,11,8,1,6],[18,6,11,8,1,15],[18,6,11,8,10,6],[18,6,11,8,10,15],[18,6,11,17,1,6],[18,6,11,17,1,15],[18,6,11,17,10,6],[18,6,11,17,10,15],[18,15,2,8,1,6],[18,15,2,8,1,15],[18,15,2,8,10,6],[18,15,2,8,10,15],[18,15,2,17,1,6],[18,15,2,17,1,15],[18,15,2,17,10,6],[18,15,2,17,10,15],[18,15,11,8,1,6],[18,15,11,8,1,15],[18,15,11,8,10,6],[18,15,11,8,10,15],[18,15,11,17,1,6],[18,15,11,17,1,15],[18,15,11,17,10,6],[18,15,11,17,10,15]] ∧
    prefixPredecessors [9,15,17,10,9,7] = [[4,17,18,4,9,13],[4,17,18,4,14,13]] ∧
    prefixPredecessors [5,7,7,4,10,8] = [[2,13,13,1,15,3],[14,2,14,9,0,8],[14,2,14,9,0,17],[14,11,14,9,0,8],[14,11,14,9,0,17]] ∧
    prefixPredecessors [5,2,17,4,0,14] = [[2,11,8,2,0,7]] ∧
    prefixPredecessors [5,2,17,9,0,4] = [[2,11,8,4,10,1]] ∧
    prefixPredecessors [9,15,8,1,0,8] = [] ∧
    prefixPredecessors [9,15,8,1,0,17] = [] ∧
    prefixPredecessors [9,15,8,10,0,8] = [[4,17,13,14,9,13]] ∧
    prefixPredecessors [9,15,8,10,0,17] = [[4,17,13,14,9,18]] ∧
    prefixPredecessors [9,15,8,10,9,17] = [[4,17,13,14,14,8]] ∧
    prefixPredecessors [9,15,17,1,0,8] = [[4,17,18,0,0,4]] ∧
    prefixPredecessors [9,15,17,1,0,17] = [[4,17,18,0,0,8]] ∧
    prefixPredecessors [9,15,17,10,0,8] = [[4,17,18,4,10,3]] ∧
    prefixPredecessors [9,15,17,10,0,17] = [[4,17,18,4,10,8]] ∧
    prefixPredecessors [9,15,17,10,9,17] = [[4,17,18,4,9,18],[4,17,18,4,14,18]] ∧
    prefixPredecessors [5,2,17,4,0,18] = [[2,11,8,2,0,9]] ∧
    prefixPredecessors [5,2,17,9,0,8] = [[2,11,8,4,10,3]] ∧
    prefixPredecessors [5,7,7,4,10,13] = [[2,13,13,1,15,6]] ∧
    prefixPredecessors [5,7,7,4,10,18] = [[2,13,13,1,15,8]] ∧
    prefixPredecessors [5,2,17,4,0,9] = [[2,11,8,2,0,4]] ∧
    prefixPredecessors [9,15,8,1,0,9] = [] ∧
    prefixPredecessors [9,15,8,1,0,18] = [] ∧
    prefixPredecessors [9,15,8,10,0,9] = [[4,17,13,14,9,14]] ∧
    prefixPredecessors [9,15,8,10,0,18] = [[4,17,13,14,9,18]] ∧
    prefixPredecessors [9,15,8,10,9,18] = [[4,17,13,14,14,8]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [9,15,17,1,0,9] = [[4,17,18,0,0,4]] ∧
    prefixPredecessors [9,15,17,1,0,18] = [[4,17,18,0,0,9]] ∧
    prefixPredecessors [9,15,17,10,0,9] = [[4,17,18,4,10,4],[4,17,18,4,10,9]] ∧
    prefixPredecessors [9,15,17,10,0,18] = [[4,17,18,4,10,8]] ∧
    prefixPredecessors [9,15,17,10,9,18] = [[4,17,18,4,14,18]] ∧
    prefixPredecessors [5,2,17,9,0,9] = [[2,11,8,4,10,4],[2,11,8,4,10,9]] ∧
    prefixPredecessors [5,7,7,4,10,14] = [[2,13,13,1,15,6]] ∧
    prefixPredecessors [5,2,13,0,0,3] = [[2,11,6,0,0,1]] ∧
    prefixPredecessors [5,2,13,0,0,8] = [[2,11,6,0,0,4]] ∧
    prefixPredecessors [9,15,0,10,9,6] = [[4,17,9,14,14,2]] ∧
    prefixPredecessors [9,15,9,10,9,6] = [[4,17,14,4,9,13],[4,17,14,4,14,12],[18,6,3,7,2,4],[18,6,3,7,2,13],[18,6,3,7,11,4],[18,6,3,7,11,13],[18,6,3,16,2,4],[18,6,3,16,2,13],[18,6,3,16,11,4],[18,6,3,16,11,13],[18,6,12,7,2,4],[18,6,12,7,2,13],[18,6,12,7,11,4],[18,6,12,7,11,13],[18,6,12,16,2,4],[18,6,12,16,2,13],[18,6,12,16,11,4],[18,6,12,16,11,13],[18,15,3,7,2,4],[18,15,3,7,2,13],[18,15,3,7,11,4],[18,15,3,7,11,13],[18,15,3,16,2,4],[18,15,3,16,2,13],[18,15,3,16,11,4],[18,15,3,16,11,13],[18,15,12,7,2,4],[18,15,12,7,2,13],[18,15,12,7,11,4],[18,15,12,7,11,13],[18,15,12,16,2,4],[18,15,12,16,2,13],[18,15,12,16,11,4],[18,15,12,16,11,13]] ∧
    prefixPredecessors [5,2,13,4,10,3] = [[2,11,6,2,5,1]] ∧
    prefixPredecessors [9,15,0,9,10,6] = [[4,17,9,14,4,13]] ∧
    prefixPredecessors [9,15,0,9,10,15] = [[4,17,9,14,4,17]] ∧
    prefixPredecessors [5,2,13,4,10,7] = [[2,11,6,2,5,3]] ∧
    prefixPredecessors [5,2,13,4,9,18] = [] ∧
    prefixPredecessors [5,2,13,4,14,17] = [[2,11,6,2,7,8]] ∧
    prefixPredecessors [5,2,17,14,9,13] = [[2,11,8,7,4,16]] ∧
    prefixPredecessors [5,2,17,14,9,17] = [[2,11,8,7,4,18]] ∧
    prefixPredecessors [9,15,18,10,9,6] = [[4,17,18,14,14,2]] ∧
    prefixPredecessors [5,2,17,14,14,7] = [[2,11,8,7,7,3]] ∧
    prefixPredecessors [9,15,18,1,8,8] = [[4,17,18,10,3,14]] ∧
    prefixPredecessors [9,15,18,1,8,17] = [[4,17,18,10,3,18]] ∧
    prefixPredecessors [9,15,18,1,17,8] = [[4,17,18,10,8,4]] ∧
    prefixPredecessors [9,15,18,1,17,17] = [[4,17,18,10,8,8]] ∧
    prefixPredecessors [9,15,18,10,8,8] = [[4,17,18,14,13,13]] ∧
    prefixPredecessors [9,15,18,10,8,17] = [[4,17,18,14,13,18]] ∧
    prefixPredecessors [9,15,18,10,17,8] = [[4,17,18,14,18,3]] ∧
    prefixPredecessors [9,15,18,10,17,17] = [[4,17,18,14,18,8]] ∧
    prefixPredecessors [5,7,3,0,10,3] = [[14,2,10,9,0,3],[14,2,10,9,0,12],[14,11,10,9,0,3],[14,11,10,9,0,12]] ∧
    prefixPredecessors [5,7,3,0,10,7] = [[14,2,10,9,0,7],[14,2,10,9,0,16],[14,11,10,9,0,7],[14,11,10,9,0,16]] ∧
    prefixPredecessors [5,7,3,5,0,3] = [[2,13,11,2,0,1]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [5,7,3,5,0,8] = [[2,13,11,2,0,4]] ∧
    prefixPredecessors [5,7,3,5,4,18] = [[2,13,11,2,2,9]] ∧
    prefixPredecessors [5,7,7,10,9,13] = [[2,13,13,4,9,16],[2,13,13,4,14,16],[14,2,5,5,4,9],[14,2,5,5,4,18],[14,2,5,5,13,18],[14,2,5,14,4,9],[14,2,5,14,4,18],[14,2,5,14,13,18],[14,2,14,5,4,9],[14,2,14,5,4,18],[14,2,14,5,13,18],[14,2,14,14,4,9],[14,2,14,14,4,18],[14,2,14,14,13,18],[14,11,5,5,4,9],[14,11,5,5,4,18],[14,11,5,5,13,18],[14,11,5,14,4,9],[14,11,5,14,4,18],[14,11,5,14,13,18],[14,11,14,5,4,9],[14,11,14,5,4,18],[14,11,14,5,13,18],[14,11,14,14,4,9],[14,11,14,14,4,18],[14,11,14,14,13,18]] ∧
    prefixPredecessors [5,7,7,10,9,17] = [[2,13,13,4,9,18],[2,13,13,4,14,18]] ∧
    prefixPredecessors [5,7,7,15,4,8] = [[2,13,13,7,2,4],[14,2,5,9,14,3],[14,2,5,9,14,12],[14,11,5,9,14,3],[14,11,5,9,14,12]] ∧
    prefixPredecessors [5,7,7,15,9,7] = [[2,13,13,7,4,13],[14,2,5,9,9,17],[14,11,5,9,9,17]] ∧
    prefixPredecessors [1,15,2,9,2,6] = [] ∧
    prefixPredecessors [1,15,2,9,2,4] = [] ∧
    prefixPredecessors [1,15,2,9,2,7] = [] ∧
    prefixPredecessors [1,15,3,10,9,11] = [] ∧
    prefixPredecessors [12,7,1,0,0,4] = [[6,3,10,9,9,11]] ∧
    prefixPredecessors [12,7,1,0,0,13] = [[6,3,10,9,9,16]] ∧
    prefixPredecessors [12,7,10,0,0,4] = [] ∧
    prefixPredecessors [12,7,10,0,0,13] = [] ∧
    prefixPredecessors [12,7,10,9,9,13] = [[6,3,15,4,4,16],[6,3,15,9,4,6],[6,3,15,9,9,6]] ∧
    prefixPredecessors [12,16,1,0,0,4] = [] ∧
    prefixPredecessors [12,16,1,0,0,13] = [] ∧
    prefixPredecessors [12,16,10,0,0,4] = [[6,8,5,0,0,2]] ∧
    prefixPredecessors [12,16,10,0,0,13] = [[6,8,5,0,0,6]] ∧
    prefixPredecessors [12,16,10,9,9,13] = [[6,8,5,4,9,16],[6,8,5,4,14,16]] ∧
    prefixPredecessors [1,15,3,10,9,13] = [] ∧
    prefixPredecessors [12,7,1,0,0,7] = [[6,3,10,9,9,13]] ∧
    prefixPredecessors [12,7,1,0,0,16] = [[6,3,10,9,9,17]] ∧
    prefixPredecessors [12,7,10,0,0,7] = [] ∧
    prefixPredecessors [12,7,10,0,0,16] = [] ∧
    prefixPredecessors [12,7,10,9,9,16] = [[6,3,15,4,4,18],[6,3,15,9,4,8],[6,3,15,9,9,7]] ∧
    prefixPredecessors [12,16,1,0,0,7] = [] ∧
    prefixPredecessors [12,16,1,0,0,16] = [] ∧
    prefixPredecessors [12,16,10,0,0,7] = [[6,8,5,0,0,3]] ∧
    prefixPredecessors [12,16,10,0,0,16] = [[6,8,5,0,0,8]] ∧
    prefixPredecessors [12,16,10,9,9,16] = [[6,8,5,4,9,18],[6,8,5,4,14,17]] ∧
    prefixPredecessors [1,15,3,11,12,3] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [12,7,1,2,3,4] = [[6,3,10,10,11,1]] ∧
    prefixPredecessors [12,7,1,2,3,13] = [[6,3,10,10,11,6]] ∧
    prefixPredecessors [12,7,1,2,12,4] = [[6,3,10,10,15,11]] ∧
    prefixPredecessors [12,7,1,2,12,13] = [[6,3,10,10,15,16]] ∧
    prefixPredecessors [12,7,1,11,3,4] = [[6,3,10,15,1,2]] ∧
    prefixPredecessors [12,7,1,11,3,13] = [[6,3,10,15,1,6]] ∧
    prefixPredecessors [12,7,1,11,12,4] = [[6,3,10,15,5,12]] ∧
    prefixPredecessors [12,7,1,11,12,13] = [[6,3,10,15,5,16]] ∧
    prefixPredecessors [12,7,10,2,3,4] = [[6,3,15,0,11,11]] ∧
    prefixPredecessors [12,7,10,2,3,13] = [[6,3,15,0,11,16]] ∧
    prefixPredecessors [12,7,10,2,12,4] = [[6,3,15,0,16,1]] ∧
    prefixPredecessors [12,7,10,2,12,13] = [[6,3,15,0,16,6]] ∧
    prefixPredecessors [12,7,10,11,3,4] = [[6,3,15,5,1,12]] ∧
    prefixPredecessors [12,7,10,11,3,13] = [[6,3,15,5,1,16]] ∧
    prefixPredecessors [12,7,10,11,12,4] = [[6,3,15,5,6,2]] ∧
    prefixPredecessors [12,7,10,11,12,13] = [[6,3,15,5,6,6]] ∧
    prefixPredecessors [12,16,1,2,3,4] = [[6,8,0,11,1,2]] ∧
    prefixPredecessors [12,16,1,2,3,13] = [[6,8,0,11,1,6]] ∧
    prefixPredecessors [12,16,1,2,12,4] = [[6,8,0,11,5,12]] ∧
    prefixPredecessors [12,16,1,2,12,13] = [[6,8,0,11,5,16]] ∧
    prefixPredecessors [12,16,1,11,3,4] = [[6,8,0,15,11,1]] ∧
    prefixPredecessors [12,16,1,11,3,13] = [[6,8,0,15,11,6]] ∧
    prefixPredecessors [12,16,1,11,12,4] = [[6,8,0,15,15,11]] ∧
    prefixPredecessors [12,16,1,11,12,13] = [[6,8,0,15,15,16]] ∧
    prefixPredecessors [12,16,10,2,3,4] = [[6,8,5,1,1,12]] ∧
    prefixPredecessors [12,16,10,2,3,13] = [[6,8,5,1,1,16]] ∧
    prefixPredecessors [12,16,10,2,12,4] = [[6,8,5,1,6,2]] ∧
    prefixPredecessors [12,16,10,2,12,13] = [[6,8,5,1,6,6]] ∧
    prefixPredecessors [12,16,10,11,3,4] = [[6,8,5,5,11,11]] ∧
    prefixPredecessors [12,16,10,11,3,13] = [[6,8,5,5,11,16]] ∧
    prefixPredecessors [12,16,10,11,12,4] = [[6,8,5,5,16,1]] ∧
    prefixPredecessors [12,16,10,11,12,13] = [[6,8,5,5,16,6]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows04.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows04.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows04.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows04.rows_03

end Actual196C2BOneTerminalAOneSavedRows04
