import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 focused packets 16.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows09

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [5,1,12,11,6,4] = [[2,10,15,15,2,12]] ∧
    prefixPredecessors [5,1,12,15,16,4] = [[2,10,15,17,7,12]] ∧
    prefixPredecessors [5,1,12,15,16,9] = [[2,10,15,17,7,9],[2,10,15,17,7,14]] ∧
    prefixPredecessors [5,1,17,1,6,9] = [[2,10,18,0,3,4]] ∧
    prefixPredecessors [5,1,17,1,6,14] = [[2,10,18,0,3,7]] ∧
    prefixPredecessors [5,1,17,5,16,14] = [[2,10,18,2,8,7]] ∧
    prefixPredecessors [5,6,2,11,16,4] = [[2,13,0,15,17,11]] ∧
    prefixPredecessors [5,6,2,11,16,9] = [[2,13,0,15,17,14]] ∧
    prefixPredecessors [5,6,2,16,6,4] = [[2,13,0,18,2,12]] ∧
    prefixPredecessors [5,6,7,1,16,14] = [[2,13,3,0,18,6]] ∧
    prefixPredecessors [5,6,7,6,6,9] = [[2,13,3,3,3,4],[14,1,6,0,6,3],[14,1,6,0,6,12],[14,1,6,0,15,3],[14,1,6,0,15,12],[14,1,15,0,6,3],[14,1,15,0,6,12],[14,1,15,0,15,3],[14,1,15,0,15,12],[14,1,15,9,15,3],[14,1,15,9,15,12],[14,10,6,0,6,3],[14,10,6,0,6,12],[14,10,6,0,15,3],[14,10,6,0,15,12],[14,10,15,0,6,3],[14,10,15,0,6,12],[14,10,15,0,15,3],[14,10,15,0,15,12],[14,10,15,9,15,3],[14,10,15,9,15,12]] ∧
    prefixPredecessors [5,6,7,6,6,14] = [[2,13,3,3,3,7],[14,1,6,0,6,8],[14,1,6,0,6,17],[14,1,6,0,15,8],[14,1,6,0,15,17],[14,1,15,0,6,8],[14,1,15,0,6,17],[14,1,15,0,15,8],[14,1,15,0,15,17],[14,1,15,9,15,8],[14,1,15,9,15,17],[14,10,6,0,6,8],[14,10,6,0,6,17],[14,10,6,0,15,8],[14,10,6,0,15,17],[14,10,15,0,6,8],[14,10,15,0,6,17],[14,10,15,0,15,8],[14,10,15,0,15,17],[14,10,15,9,15,8],[14,10,15,9,15,17]] ∧
    prefixPredecessors [5,1,12,11,1,10] = [[2,10,15,15,0,5]] ∧
    prefixPredecessors [5,1,12,11,6,0] = [[2,10,15,15,2,10]] ∧
    prefixPredecessors [5,1,12,15,11,9] = [[2,10,15,17,5,4]] ∧
    prefixPredecessors [5,1,17,1,2,0] = [[2,10,18,0,1,0]] ∧
    prefixPredecessors [5,1,17,1,6,10] = [[2,10,18,0,3,5]] ∧
    prefixPredecessors [5,1,17,5,16,9] = [[2,10,18,2,8,4]] ∧
    prefixPredecessors [5,6,2,11,11,9] = [[2,13,0,15,15,4],[2,13,0,15,15,9]] ∧
    prefixPredecessors [5,6,2,16,1,10] = [[2,13,0,18,0,5]] ∧
    prefixPredecessors [5,6,2,16,6,0] = [[2,13,0,18,2,10]] ∧
    prefixPredecessors [5,6,7,1,16,9] = [[2,13,3,0,18,4],[2,13,3,0,18,9]] ∧
    prefixPredecessors [5,6,7,6,2,0] = [[2,13,3,3,1,0]] ∧
    prefixPredecessors [5,6,7,6,6,10] = [[2,13,3,3,3,5],[14,1,6,0,6,4],[14,1,6,0,6,13],[14,1,6,0,15,4],[14,1,6,0,15,13],[14,1,15,0,6,4],[14,1,15,0,6,13],[14,1,15,0,15,4],[14,1,15,0,15,13],[14,1,15,9,15,4],[14,1,15,9,15,13],[14,10,6,0,6,4],[14,10,6,0,6,13],[14,10,6,0,15,4],[14,10,6,0,15,13],[14,10,15,0,6,4],[14,10,15,0,6,13],[14,10,15,0,15,4],[14,10,15,0,15,13],[14,10,15,9,15,4],[14,10,15,9,15,13]] ∧
    prefixPredecessors [5,1,12,11,2,0] = [[2,10,15,15,0,10]] ∧
    prefixPredecessors [5,1,12,11,2,5] = [[2,10,15,15,0,12]] ∧
    prefixPredecessors [9,13,1,2,3,7] = [[4,16,10,0,11,13]] ∧
    prefixPredecessors [9,13,1,2,3,16] = [[4,16,10,0,11,17]] ∧
    prefixPredecessors [9,13,1,2,12,7] = [[4,16,10,0,16,3]] ∧
    prefixPredecessors [9,13,1,2,12,16] = [[4,16,10,0,16,7]] ∧
    prefixPredecessors [9,13,1,11,3,7] = [[4,16,10,5,1,13]] ∧
    prefixPredecessors [9,13,1,11,3,16] = [[4,16,10,5,1,18]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [9,13,1,11,12,7] = [[4,16,10,5,6,3]] ∧
    prefixPredecessors [9,13,1,11,12,16] = [[4,16,10,5,6,8]] ∧
    prefixPredecessors [9,13,10,2,3,7] = [[4,16,14,10,11,3]] ∧
    prefixPredecessors [9,13,10,2,3,16] = [[4,16,14,10,11,7]] ∧
    prefixPredecessors [9,13,10,2,12,7] = [[4,16,14,10,15,13]] ∧
    prefixPredecessors [9,13,10,2,12,16] = [[4,16,14,10,15,17]] ∧
    prefixPredecessors [9,13,10,11,3,7] = [[4,16,14,15,1,3]] ∧
    prefixPredecessors [9,13,10,11,3,16] = [[4,16,14,15,1,8]] ∧
    prefixPredecessors [9,13,10,11,12,7] = [[4,16,14,15,5,13],[18,4,6,5,7,0],[18,4,6,5,16,0],[18,4,6,5,16,9],[18,4,6,14,7,0],[18,4,6,14,16,0],[18,4,6,14,16,9],[18,4,15,5,7,0],[18,4,15,5,16,0],[18,4,15,5,16,9],[18,4,15,14,7,0],[18,4,15,14,16,0],[18,4,15,14,16,9],[18,13,6,5,7,0],[18,13,6,5,16,0],[18,13,6,5,16,9],[18,13,6,14,7,0],[18,13,6,14,16,0],[18,13,6,14,16,9],[18,13,15,5,7,0],[18,13,15,5,16,0],[18,13,15,5,16,9],[18,13,15,14,7,0],[18,13,15,14,16,0],[18,13,15,14,16,9]] ∧
    prefixPredecessors [9,13,10,11,12,16] = [[4,16,14,15,5,18],[18,4,6,5,7,9],[18,4,6,5,7,18],[18,4,6,5,16,18],[18,4,6,14,7,9],[18,4,6,14,7,18],[18,4,6,14,16,18],[18,4,15,5,7,9],[18,4,15,5,7,18],[18,4,15,5,16,18],[18,4,15,14,7,9],[18,4,15,14,7,18],[18,4,15,14,16,18],[18,13,6,5,7,9],[18,13,6,5,7,18],[18,13,6,5,16,18],[18,13,6,14,7,9],[18,13,6,14,7,18],[18,13,6,14,16,18],[18,13,15,5,7,9],[18,13,15,5,7,18],[18,13,15,5,16,18],[18,13,15,14,7,9],[18,13,15,14,7,18],[18,13,15,14,16,18]] ∧
    prefixPredecessors [5,1,12,11,6,10] = [[2,10,15,15,2,15]] ∧
    prefixPredecessors [5,1,12,11,6,15] = [[2,10,15,15,2,17]] ∧
    prefixPredecessors [5,1,12,15,12,0] = [[2,10,15,17,5,10]] ∧
    prefixPredecessors [5,1,12,15,12,4] = [[2,10,15,17,5,12]] ∧
    prefixPredecessors [5,1,12,15,16,10] = [[2,10,15,17,7,15]] ∧
    prefixPredecessors [5,1,12,15,16,14] = [[2,10,15,17,7,17]] ∧
    prefixPredecessors [5,1,17,1,2,10] = [[2,10,18,0,1,5]] ∧
    prefixPredecessors [5,1,17,1,2,15] = [[2,10,18,0,1,7]] ∧
    prefixPredecessors [5,1,17,1,7,0] = [[2,10,18,0,3,10]] ∧
    prefixPredecessors [5,1,17,1,7,5] = [[2,10,18,0,3,12]] ∧
    prefixPredecessors [5,1,17,5,12,10] = [[2,10,18,2,6,5]] ∧
    prefixPredecessors [5,1,17,5,12,14] = [[2,10,18,2,6,7]] ∧
    prefixPredecessors [5,1,17,5,17,0] = [[2,10,18,2,8,10]] ∧
    prefixPredecessors [5,1,17,5,17,4] = [[2,10,18,2,8,12]] ∧
    prefixPredecessors [5,6,2,11,12,0] = [[2,13,0,15,15,9]] ∧
    prefixPredecessors [5,6,2,11,12,4] = [[2,13,0,15,15,11]] ∧
    prefixPredecessors [5,6,2,11,16,10] = [[2,13,0,15,17,14]] ∧
    prefixPredecessors [5,6,2,11,16,14] = [[2,13,0,15,17,16]] ∧
    prefixPredecessors [5,6,2,16,2,0] = [[2,13,0,18,0,10]] ∧
    prefixPredecessors [5,6,2,16,2,5] = [[2,13,0,18,0,12]] ∧
    prefixPredecessors [5,6,2,16,6,10] = [[2,13,0,18,2,15]] ∧
    prefixPredecessors [5,6,2,16,6,15] = [[2,13,0,18,2,17]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows09.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows09.rows_01

end Actual196C2BOneTerminalAOneSavedRows09
