import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from the saved terminal a=1 sixth packet.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196C2BOneTerminalAOneSavedRows05

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,16,4,17,16,15] = [] ∧
    prefixPredecessors [1,16,4,17,16,16] = [] ∧
    prefixPredecessors [1,16,6,0,7,13] = [] ∧
    prefixPredecessors [1,16,6,1,10,1] = [] ∧
    prefixPredecessors [1,16,6,1,10,3] = [] ∧
    prefixPredecessors [5,2,13,0,0,4] = [[2,11,6,0,0,2]] ∧
    prefixPredecessors [9,15,0,10,9,7] = [[4,17,9,14,14,3]] ∧
    prefixPredecessors [9,15,9,10,9,7] = [[4,17,14,4,9,13],[4,17,14,4,14,13],[18,6,3,7,2,5],[18,6,3,7,2,14],[18,6,3,7,11,5],[18,6,3,7,11,14],[18,6,3,16,2,5],[18,6,3,16,2,14],[18,6,3,16,11,5],[18,6,3,16,11,14],[18,6,12,7,2,5],[18,6,12,7,2,14],[18,6,12,7,11,5],[18,6,12,7,11,14],[18,6,12,16,2,5],[18,6,12,16,2,14],[18,6,12,16,11,5],[18,6,12,16,11,14],[18,15,3,7,2,5],[18,15,3,7,2,14],[18,15,3,7,11,5],[18,15,3,7,11,14],[18,15,3,16,2,5],[18,15,3,16,2,14],[18,15,3,16,11,5],[18,15,3,16,11,14],[18,15,12,7,2,5],[18,15,12,7,2,14],[18,15,12,7,11,5],[18,15,12,7,11,14],[18,15,12,16,2,5],[18,15,12,16,2,14],[18,15,12,16,11,5],[18,15,12,16,11,14]] ∧
    prefixPredecessors [9,15,0,9,10,7] = [[4,17,9,14,4,13]] ∧
    prefixPredecessors [9,15,0,9,10,16] = [[4,17,9,14,4,18]] ∧
    prefixPredecessors [5,2,13,4,10,8] = [[2,11,6,2,5,4]] ∧
    prefixPredecessors [5,2,13,4,14,18] = [[2,11,6,2,7,9]] ∧
    prefixPredecessors [5,2,17,14,9,18] = [] ∧
    prefixPredecessors [9,15,18,10,9,7] = [[4,17,18,14,14,3]] ∧
    prefixPredecessors [5,2,17,14,14,8] = [[2,11,8,7,7,4]] ∧
    prefixPredecessors [9,15,18,1,8,9] = [[4,17,18,10,3,9],[4,17,18,10,3,14]] ∧
    prefixPredecessors [9,15,18,1,8,18] = [] ∧
    prefixPredecessors [9,15,18,1,17,18] = [[4,17,18,10,8,9]] ∧
    prefixPredecessors [9,15,18,10,8,9] = [[4,17,18,14,13,14]] ∧
    prefixPredecessors [9,15,18,10,8,18] = [[4,17,18,14,13,18]] ∧
    prefixPredecessors [9,15,18,10,17,18] = [[4,17,18,14,18,8]] ∧
    prefixPredecessors [5,7,3,0,10,8] = [[14,2,10,9,0,8],[14,2,10,9,0,17],[14,11,10,9,0,8],[14,11,10,9,0,17]] ∧
    prefixPredecessors [5,7,3,5,0,4] = [[2,13,11,2,0,2]] ∧
    prefixPredecessors [5,7,7,10,9,18] = [[2,13,13,4,14,18]] ∧
    prefixPredecessors [5,7,7,15,9,8] = [[2,13,13,7,4,14],[14,2,5,9,9,18],[14,11,5,9,9,18]] ∧
    prefixPredecessors [9,15,0,10,9,9] = [[4,17,9,14,14,4],[4,17,9,14,14,9]] ∧
    prefixPredecessors [9,15,9,10,9,9] = [[4,17,14,4,9,9],[4,17,14,4,9,14],[4,17,14,4,14,14],[18,6,3,7,2,7],[18,6,3,7,2,16],[18,6,3,7,11,7],[18,6,3,7,11,16],[18,6,3,16,2,7],[18,6,3,16,2,16],[18,6,3,16,11,7],[18,6,3,16,11,16],[18,6,12,7,2,7],[18,6,12,7,2,16],[18,6,12,7,11,7],[18,6,12,7,11,16],[18,6,12,16,2,7],[18,6,12,16,2,16],[18,6,12,16,11,7],[18,6,12,16,11,16],[18,15,3,7,2,7],[18,15,3,7,2,16],[18,15,3,7,11,7],[18,15,3,7,11,16],[18,15,3,16,2,7],[18,15,3,16,2,16],[18,15,3,16,11,7],[18,15,3,16,11,16],[18,15,12,7,2,7],[18,15,12,7,2,16],[18,15,12,7,11,7],[18,15,12,7,11,16],[18,15,12,16,2,7],[18,15,12,16,2,16],[18,15,12,16,11,7],[18,15,12,16,11,16]] ∧
    prefixPredecessors [5,2,13,0,0,9] = [[2,11,6,0,0,4]] ∧
    prefixPredecessors [9,15,0,10,9,8] = [[4,17,9,14,14,3]] ∧
    prefixPredecessors [9,15,9,10,9,8] = [[4,17,14,4,9,14],[4,17,14,4,14,13],[18,6,3,7,2,6],[18,6,3,7,2,15],[18,6,3,7,11,6],[18,6,3,7,11,15],[18,6,3,16,2,6],[18,6,3,16,2,15],[18,6,3,16,11,6],[18,6,3,16,11,15],[18,6,12,7,2,6],[18,6,12,7,2,15],[18,6,12,7,11,6],[18,6,12,7,11,15],[18,6,12,16,2,6],[18,6,12,16,2,15],[18,6,12,16,11,6],[18,6,12,16,11,15],[18,15,3,7,2,6],[18,15,3,7,2,15],[18,15,3,7,11,6],[18,15,3,7,11,15],[18,15,3,16,2,6],[18,15,3,16,2,15],[18,15,3,16,11,6],[18,15,3,16,11,15],[18,15,12,7,2,6],[18,15,12,7,2,15],[18,15,12,7,11,6],[18,15,12,7,11,15],[18,15,12,16,2,6],[18,15,12,16,2,15],[18,15,12,16,11,6],[18,15,12,16,11,15]] ∧
    prefixPredecessors [5,2,13,4,10,4] = [[2,11,6,2,5,2]] ∧
    prefixPredecessors [5,2,13,4,10,9] = [[2,11,6,2,5,4]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [9,15,0,9,10,8] = [[4,17,9,14,4,14]] ∧
    prefixPredecessors [9,15,0,9,10,17] = [[4,17,9,14,4,18]] ∧
    prefixPredecessors [5,2,17,14,9,14] = [[2,11,8,7,4,17]] ∧
    prefixPredecessors [9,15,18,10,9,9] = [[4,17,18,14,14,4],[4,17,18,14,14,9]] ∧
    prefixPredecessors [9,15,18,10,9,8] = [[4,17,18,14,14,3]] ∧
    prefixPredecessors [5,7,3,0,10,4] = [[14,2,10,9,0,4],[14,2,10,9,0,13],[14,11,10,9,0,4],[14,11,10,9,0,13]] ∧
    prefixPredecessors [5,7,3,0,10,9] = [[14,2,10,9,0,9],[14,2,10,9,0,18],[14,11,10,9,0,9],[14,11,10,9,0,18]] ∧
    prefixPredecessors [5,7,3,5,0,9] = [[2,13,11,2,0,4]] ∧
    prefixPredecessors [5,7,7,10,9,14] = [[2,13,13,4,9,17],[2,13,13,4,14,16],[14,2,5,5,4,9],[14,2,5,14,4,9],[14,2,14,5,4,9],[14,2,14,14,4,9],[14,11,5,5,4,9],[14,11,5,14,4,9],[14,11,14,5,4,9],[14,11,14,14,4,9]] ∧
    prefixPredecessors [5,7,7,15,4,9] = [[2,13,13,7,2,4],[14,2,5,9,14,4],[14,2,5,9,14,13],[14,11,5,9,14,4],[14,11,5,9,14,13]] ∧
    prefixPredecessors [5,2,13,1,2,12] = [[2,11,6,0,11,5]] ∧
    prefixPredecessors [9,15,0,3,2,2] = [[4,17,9,11,0,11]] ∧
    prefixPredecessors [9,15,0,3,2,11] = [[4,17,9,11,0,15]] ∧
    prefixPredecessors [9,15,0,3,11,2] = [[4,17,9,11,5,1]] ∧
    prefixPredecessors [9,15,0,3,11,11] = [[4,17,9,11,5,5]] ∧
    prefixPredecessors [9,15,0,12,2,2] = [[4,17,9,15,10,10]] ∧
    prefixPredecessors [9,15,0,12,2,11] = [[4,17,9,15,10,15]] ∧
    prefixPredecessors [9,15,0,12,11,2] = [[4,17,9,15,15,0]] ∧
    prefixPredecessors [9,15,0,12,11,11] = [[4,17,9,15,15,5]] ∧
    prefixPredecessors [9,15,9,12,2,2] = [[4,17,14,5,11,0]] ∧
    prefixPredecessors [9,15,9,12,2,11] = [[4,17,14,5,11,5]] ∧
    prefixPredecessors [9,15,9,12,11,2] = [[4,17,14,5,15,10],[18,6,3,9,2,0],[18,6,3,18,2,0],[18,6,3,18,11,0],[18,6,3,18,11,9],[18,6,12,18,2,0],[18,6,12,18,11,0],[18,6,12,18,11,9],[18,15,3,9,2,0],[18,15,3,18,2,0],[18,15,3,18,11,0],[18,15,3,18,11,9],[18,15,12,18,2,0],[18,15,12,18,11,0],[18,15,12,18,11,9]] ∧
    prefixPredecessors [9,15,9,12,11,11] = [[4,17,14,5,15,15],[18,6,3,9,2,9],[18,6,3,9,2,18],[18,6,3,18,2,9],[18,6,3,18,2,18],[18,6,3,18,11,18],[18,6,12,18,2,9],[18,6,12,18,2,18],[18,6,12,18,11,18],[18,15,3,9,2,9],[18,15,3,9,2,18],[18,15,3,18,2,9],[18,15,3,18,2,18],[18,15,3,18,11,18],[18,15,12,18,2,9],[18,15,12,18,2,18],[18,15,12,18,11,18]] ∧
    prefixPredecessors [5,2,13,1,2,16] = [[2,11,6,0,11,7]] ∧
    prefixPredecessors [5,2,13,1,7,2] = [[2,11,6,0,13,10]] ∧
    prefixPredecessors [5,2,13,1,7,6] = [[2,11,6,0,13,12]] ∧
    prefixPredecessors [5,2,13,5,12,11] = [[2,11,6,2,16,5]] ∧
    prefixPredecessors [5,2,13,5,12,16] = [[2,11,6,2,16,7]] ∧
    prefixPredecessors [5,2,13,5,17,1] = [[2,11,6,2,18,10]] ∧
    prefixPredecessors [5,2,13,5,17,6] = [[2,11,6,2,18,12]] ∧
    prefixPredecessors [5,2,17,11,2,2] = [[2,11,8,5,11,0]] ∧
    prefixPredecessors [5,2,17,11,2,6] = [[2,11,8,5,11,2]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [5,2,17,11,6,12] = [[2,11,8,5,13,5]] ∧
    prefixPredecessors [5,2,17,11,6,16] = [[2,11,8,5,13,7]] ∧
    prefixPredecessors [5,2,17,15,12,1] = [[2,11,8,7,16,0]] ∧
    prefixPredecessors [9,15,18,3,2,2] = [[4,17,18,11,0,11]] ∧
    prefixPredecessors [9,15,18,3,2,11] = [[4,17,18,11,0,15]] ∧
    prefixPredecessors [9,15,18,3,11,2] = [[4,17,18,11,5,1]] ∧
    prefixPredecessors [9,15,18,3,11,11] = [[4,17,18,11,5,5]] ∧
    prefixPredecessors [9,15,18,12,2,2] = [[4,17,18,15,10,10]] ∧
    prefixPredecessors [9,15,18,12,2,11] = [[4,17,18,15,10,15]] ∧
    prefixPredecessors [9,15,18,12,11,2] = [[4,17,18,15,15,0]] ∧
    prefixPredecessors [9,15,18,12,11,11] = [[4,17,18,15,15,5]] ∧
    prefixPredecessors [5,2,17,15,12,6] = [[2,11,8,7,16,2]] ∧
    prefixPredecessors [5,2,17,15,16,11] = [[2,11,8,7,18,5]] ∧
    prefixPredecessors [5,2,17,15,16,16] = [[2,11,8,7,18,7]] ∧
    prefixPredecessors [5,7,3,1,12,11] = [[2,13,11,0,6,5]] ∧
    prefixPredecessors [5,7,3,1,12,16] = [[2,13,11,0,6,8]] ∧
    prefixPredecessors [5,7,3,1,17,1] = [[2,13,11,0,8,10]] ∧
    prefixPredecessors [5,7,3,1,17,6] = [[2,13,11,0,8,13]] ∧
    prefixPredecessors [5,7,3,6,2,12] = [[2,13,11,2,11,5]] ∧
    prefixPredecessors [5,7,3,6,2,16] = [[2,13,11,2,11,7]] ∧
    prefixPredecessors [5,7,3,6,7,2] = [[2,13,11,2,13,10],[14,2,1,5,2,0],[14,2,1,5,11,0],[14,2,1,5,11,9],[14,2,1,14,2,0],[14,2,1,14,11,0],[14,2,1,14,11,9],[14,2,10,5,2,0],[14,2,10,5,11,0],[14,2,10,5,11,9],[14,2,10,14,2,0],[14,2,10,14,11,0],[14,2,10,14,11,9],[14,11,1,5,2,0],[14,11,1,5,11,0],[14,11,1,5,11,9],[14,11,1,14,2,0],[14,11,1,14,11,0],[14,11,1,14,11,9],[14,11,10,5,2,0],[14,11,10,5,11,0],[14,11,10,5,11,9],[14,11,10,14,2,0],[14,11,10,14,11,0],[14,11,10,14,11,9]] ∧
    prefixPredecessors [5,7,3,6,7,6] = [[2,13,11,2,13,12],[14,2,1,5,2,4],[14,2,1,5,2,13],[14,2,1,5,11,4],[14,2,1,5,11,13],[14,2,1,14,2,4],[14,2,1,14,2,13],[14,2,1,14,11,4],[14,2,1,14,11,13],[14,2,10,5,2,4],[14,2,10,5,2,13],[14,2,10,5,11,4],[14,2,10,5,11,13],[14,2,10,14,2,4],[14,2,10,14,2,13],[14,2,10,14,11,4],[14,2,10,14,11,13],[14,11,1,5,2,4],[14,11,1,5,2,13],[14,11,1,5,11,4],[14,11,1,5,11,13],[14,11,1,14,2,4],[14,11,1,14,2,13],[14,11,1,14,11,4],[14,11,1,14,11,13],[14,11,10,5,2,4],[14,11,10,5,2,13],[14,11,10,5,11,4],[14,11,10,5,11,13],[14,11,10,14,2,4],[14,11,10,14,2,13],[14,11,10,14,11,4],[14,11,10,14,11,13]] ∧
    prefixPredecessors [5,7,7,11,12,1] = [[2,13,13,5,6,0]] ∧
    prefixPredecessors [5,7,7,11,12,6] = [[2,13,13,5,6,3],[14,2,5,6,6,0],[14,2,5,6,15,0],[14,2,5,6,15,9],[14,2,5,15,6,0],[14,2,5,15,15,0],[14,2,5,15,15,9],[14,2,14,6,6,0],[14,2,14,6,15,0],[14,2,14,6,15,9],[14,2,14,15,6,0],[14,2,14,15,15,0],[14,2,14,15,15,9],[14,11,5,6,6,0],[14,11,5,6,15,0],[14,11,5,6,15,9],[14,11,5,15,6,0],[14,11,5,15,15,0],[14,11,5,15,15,9],[14,11,14,6,6,0],[14,11,14,6,15,0],[14,11,14,6,15,9],[14,11,14,15,6,0],[14,11,14,15,15,0],[14,11,14,15,15,9]] ∧
    prefixPredecessors [5,7,7,11,16,11] = [[2,13,13,5,8,5]] ∧
    prefixPredecessors [5,7,7,11,16,16] = [[2,13,13,5,8,8]] ∧
    prefixPredecessors [5,7,7,16,2,2] = [[2,13,13,7,11,0]] ∧
    prefixPredecessors [5,7,7,16,2,6] = [[2,13,13,7,11,2]] ∧
    prefixPredecessors [5,7,7,16,6,12] = [[2,13,13,7,13,5]] ∧
    prefixPredecessors [5,7,7,16,6,16] = [[2,13,13,7,13,7]] ∧
    prefixPredecessors [5,2,13,1,2,9] = [[2,11,6,0,11,4],[2,11,6,0,11,9]] ∧
    prefixPredecessors [5,2,13,1,2,14] = [[2,11,6,0,11,6]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [9,15,0,3,2,7] = [[4,17,9,11,0,13]] ∧
    prefixPredecessors [9,15,0,3,2,16] = [[4,17,9,11,0,18]] ∧
    prefixPredecessors [9,15,0,3,11,7] = [[4,17,9,11,5,3]] ∧
    prefixPredecessors [9,15,0,3,11,16] = [[4,17,9,11,5,8]] ∧
    prefixPredecessors [9,15,0,12,2,7] = [[4,17,9,15,10,13]] ∧
    prefixPredecessors [9,15,0,12,2,16] = [[4,17,9,15,10,17]] ∧
    prefixPredecessors [9,15,0,12,11,7] = [[4,17,9,15,15,3]] ∧
    prefixPredecessors [9,15,0,12,11,16] = [[4,17,9,15,15,7]] ∧
    prefixPredecessors [9,15,9,12,2,7] = [[4,17,14,5,11,3]] ∧
    prefixPredecessors [9,15,9,12,2,16] = [[4,17,14,5,11,7]] ∧
    prefixPredecessors [9,15,9,12,11,7] = [[4,17,14,5,15,13],[18,6,3,9,2,5],[18,6,3,9,2,14],[18,6,3,18,2,5],[18,6,3,18,2,14],[18,6,3,18,11,5],[18,6,3,18,11,14],[18,6,12,18,2,5],[18,6,12,18,2,14],[18,6,12,18,11,5],[18,6,12,18,11,14],[18,15,3,9,2,5],[18,15,3,9,2,14],[18,15,3,18,2,5],[18,15,3,18,2,14],[18,15,3,18,11,5],[18,15,3,18,11,14],[18,15,12,18,2,5],[18,15,12,18,2,14],[18,15,12,18,11,5],[18,15,12,18,11,14]] ∧
    prefixPredecessors [9,15,9,12,11,16] = [[4,17,14,5,15,17]] ∧
    prefixPredecessors [5,2,13,1,7,9] = [[2,11,6,0,13,14]] ∧
    prefixPredecessors [5,2,13,5,12,14] = [[2,11,6,2,16,6]] ∧
    prefixPredecessors [5,2,13,5,12,18] = [[2,11,6,2,16,8]] ∧
    prefixPredecessors [5,2,13,5,17,8] = [[2,11,6,2,18,13]] ∧
    prefixPredecessors [5,2,17,11,2,4] = [[2,11,8,5,11,1]] ∧
    prefixPredecessors [5,2,17,11,2,9] = [[2,11,8,5,11,4],[2,11,8,5,11,9]] ∧
    prefixPredecessors [5,2,17,15,12,4] = [[2,11,8,7,16,1]] ∧
    prefixPredecessors [5,2,17,15,12,9] = [[2,11,8,7,16,4],[2,11,8,7,16,9]] ∧
    prefixPredecessors [9,15,18,3,2,7] = [[4,17,18,11,0,13]] ∧
    prefixPredecessors [9,15,18,3,2,16] = [[4,17,18,11,0,18]] ∧
    prefixPredecessors [9,15,18,3,11,7] = [[4,17,18,11,5,3]] ∧
    prefixPredecessors [9,15,18,3,11,16] = [[4,17,18,11,5,8]] ∧
    prefixPredecessors [9,15,18,12,2,7] = [[4,17,18,15,10,13]] ∧
    prefixPredecessors [9,15,18,12,2,16] = [[4,17,18,15,10,17]] ∧
    prefixPredecessors [9,15,18,12,11,7] = [[4,17,18,15,15,3]] ∧
    prefixPredecessors [9,15,18,12,11,16] = [[4,17,18,15,15,7]] ∧
    prefixPredecessors [5,2,17,15,12,8] = [[2,11,8,7,16,3]] ∧
    prefixPredecessors [5,2,17,15,16,18] = [[2,11,8,7,18,8]] ∧
    prefixPredecessors [5,7,3,1,12,14] = [[2,13,11,0,6,7]] ∧
    prefixPredecessors [5,7,3,1,12,18] = [[2,13,11,0,6,9]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows05.rows_00
#print axioms Actual196C2BOneTerminalAOneSavedRows05.rows_01
#print axioms Actual196C2BOneTerminalAOneSavedRows05.rows_02
#print axioms Actual196C2BOneTerminalAOneSavedRows05.rows_03

end Actual196C2BOneTerminalAOneSavedRows05
