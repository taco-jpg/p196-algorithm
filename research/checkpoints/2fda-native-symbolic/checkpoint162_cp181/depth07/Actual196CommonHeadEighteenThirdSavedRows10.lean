import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from a saved local third-head18 continuation.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows10

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,15,8,12,17,4,15,1] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,1,7] = [[3,10,16,0,15,15,10,3]] ∧
    prefixPredecessors [3,10,16,0,15,15,10,3] = [[1,15,7,10,7,7,15,1]] ∧
    prefixPredecessors [1,15,7,10,7,7,15,1] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,11,6] = [[3,10,16,0,15,17,15,2]] ∧
    prefixPredecessors [3,10,16,0,15,17,15,2] = [[1,15,7,10,7,8,17,10]] ∧
    prefixPredecessors [1,15,7,10,7,8,17,10] = [] ∧
    prefixPredecessors [7,1,13,2,16,2,1,17] = [[3,10,16,0,18,0,10,18]] ∧
    prefixPredecessors [3,10,16,0,18,0,10,18] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,11,16] = [[3,10,16,0,18,2,15,17]] ∧
    prefixPredecessors [3,10,16,0,18,2,15,17] = [[1,15,7,10,8,11,7,8]] ∧
    prefixPredecessors [1,15,7,10,8,11,7,8] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,11,6] = [[3,10,16,3,0,16,5,3]] ∧
    prefixPredecessors [3,10,16,3,0,16,5,3] = [[1,15,7,11,9,17,12,1]] ∧
    prefixPredecessors [1,15,7,11,9,17,12,1] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,1,7] = [[3,10,16,3,0,18,10,3]] ∧
    prefixPredecessors [3,10,16,3,0,18,10,3] = [[1,15,7,11,9,18,14,11]] ∧
    prefixPredecessors [1,15,7,11,9,18,14,11] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,11,16] = [[3,10,16,3,3,1,5,18]] ∧
    prefixPredecessors [3,10,16,3,3,1,5,18] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,1,17] = [[3,10,16,3,3,3,10,18]] ∧
    prefixPredecessors [3,10,16,3,3,3,10,18] = [[1,15,7,11,11,1,5,9]] ∧
    prefixPredecessors [1,15,7,11,11,1,5,9] = [] ∧
    prefixPredecessors [7,1,17,12,11,2,1,17] = [[3,10,18,5,15,10,10,8]] ∧
    prefixPredecessors [3,10,18,5,15,10,10,8] = [[1,15,8,12,17,4,15,3]] ∧
    prefixPredecessors [1,15,8,12,17,4,15,3] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,11,16] = [[3,10,18,5,15,12,15,7]] ∧
    prefixPredecessors [3,10,18,5,15,12,15,7] = [[1,15,8,12,17,5,17,13]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,13] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,1,7] = [[3,10,18,5,17,15,10,3]] ∧
    prefixPredecessors [3,10,18,5,17,15,10,3] = [[1,15,8,12,18,7,5,1]] ∧
    prefixPredecessors [1,15,8,12,18,7,5,1] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [7,1,17,12,15,16,11,6] = [[3,10,18,5,17,17,15,2]] ∧
    prefixPredecessors [3,10,18,5,17,17,15,2] = [[1,15,8,12,18,8,7,11]] ∧
    prefixPredecessors [1,15,8,12,18,8,7,11] = [] ∧
    prefixPredecessors [7,1,17,17,1,2,11,16] = [[3,10,18,8,0,11,5,8]] ∧
    prefixPredecessors [3,10,18,8,0,11,5,8] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,1,17] = [[3,10,18,8,0,13,10,8]] ∧
    prefixPredecessors [3,10,18,8,0,13,10,8] = [] ∧
    prefixPredecessors [7,1,17,17,5,12,11,6] = [[3,10,18,8,2,16,5,3]] ∧
    prefixPredecessors [3,10,18,8,2,16,5,3] = [[1,15,8,14,0,18,2,1]] ∧
    prefixPredecessors [1,15,8,14,0,18,2,1] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,1,7] = [[3,10,18,8,2,18,10,3]] ∧
    prefixPredecessors [3,10,18,8,2,18,10,3] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,15,16] = [[3,13,1,1,10,15,17,7]] ∧
    prefixPredecessors [3,13,1,1,10,15,17,7] = [[1,16,10,0,5,7,18,13]] ∧
    prefixPredecessors [1,16,10,0,5,7,18,13] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,5,17] = [[3,13,1,1,10,18,2,8]] ∧
    prefixPredecessors [3,13,1,1,10,18,2,8] = [[1,16,10,0,5,9,1,4]] ∧
    prefixPredecessors [1,16,10,0,5,9,1,4] = [] ∧
    prefixPredecessors [7,6,3,3,6,2,16,6] = [[3,13,1,1,13,0,18,2]] ∧
    prefixPredecessors [3,13,1,1,13,0,18,2] = [[1,16,10,0,6,10,8,11]] ∧
    prefixPredecessors [1,16,10,0,6,10,8,11] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,6,7] = [[3,13,1,1,13,3,3,3]] ∧
    prefixPredecessors [3,13,1,1,13,3,3,3] = [[1,16,10,0,6,11,11,1]] ∧
    prefixPredecessors [1,16,10,0,6,11,11,1] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,5,17] = [[3,13,1,3,15,15,12,8]] ∧
    prefixPredecessors [3,13,1,3,15,15,12,8] = [[1,16,10,1,7,17,15,13]] ∧
    prefixPredecessors [1,16,10,1,7,17,15,13] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,15,16] = [[3,13,1,3,15,17,17,7]] ∧
    prefixPredecessors [3,13,1,3,15,17,17,7] = [[1,16,10,1,7,18,18,3]] ∧
    prefixPredecessors [1,16,10,1,7,18,18,3] = [] ∧
    prefixPredecessors [7,6,3,7,16,2,6,7] = [[3,13,1,3,18,0,13,3]] ∧
    prefixPredecessors [3,13,1,3,18,0,13,3] = [[1,16,10,1,9,0,6,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [1,16,10,1,9,0,6,11] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,16,6] = [[3,13,1,3,18,2,18,2]] ∧
    prefixPredecessors [3,13,1,3,18,2,18,2] = [[1,16,10,1,9,1,9,1]] ∧
    prefixPredecessors [1,16,10,1,9,1,9,1] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,16,6] = [[3,13,3,6,10,10,17,12]] ∧
    prefixPredecessors [3,13,3,6,10,10,17,12] = [[1,16,11,2,15,4,18,15]] ∧
    prefixPredecessors [7,6,7,13,1,7,6,7] = [[3,13,3,6,10,13,2,13]] ∧
    prefixPredecessors [3,13,3,6,10,13,2,13] = [[1,16,11,2,15,6,1,6]] ∧
    prefixPredecessors [7,6,7,13,5,12,15,12] = [[3,13,3,6,12,15,17,5]] ∧
    prefixPredecessors [3,13,3,6,12,15,17,5] = [[1,16,11,2,16,7,8,12]] ∧
    prefixPredecessors [7,6,7,13,5,12,15,16] = [[3,13,3,6,12,15,17,7]] ∧
    prefixPredecessors [3,13,3,6,12,15,17,7] = [[1,16,11,2,16,7,8,13]] ∧
    prefixPredecessors [7,6,7,13,5,17,1,2] = [[3,13,3,6,12,18,0,1]] ∧
    prefixPredecessors [3,13,3,6,12,18,0,1] = [[1,16,11,2,16,8,10,0]] ∧
    prefixPredecessors [1,16,11,2,16,8,10,0] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,1,7] = [[3,13,3,6,12,18,0,3]] ∧
    prefixPredecessors [3,13,3,6,12,18,0,3] = [[1,16,11,2,16,8,10,1]] ∧
    prefixPredecessors [1,16,11,2,16,8,10,1] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,5,12] = [[3,13,3,6,12,18,2,6]] ∧
    prefixPredecessors [3,13,3,6,12,18,2,6] = [[1,16,11,2,16,8,11,2]] ∧
    prefixPredecessors [7,6,7,13,5,17,5,17] = [[3,13,3,6,12,18,2,8]] ∧
    prefixPredecessors [3,13,3,6,12,18,2,8] = [[1,16,11,2,16,8,11,3]] ∧
    prefixPredecessors [7,6,7,17,11,2,1,12] = [[3,13,3,8,15,10,10,5]] ∧
    prefixPredecessors [3,13,3,8,15,10,10,5] = [[1,16,11,3,17,14,14,12]] ∧
    prefixPredecessors [1,16,11,3,17,14,14,12] = [] ∧
    prefixPredecessors [7,6,7,17,11,2,1,17] = [[3,13,3,8,15,10,10,8]] ∧
    prefixPredecessors [3,13,3,8,15,10,10,8] = [[1,16,11,3,17,14,14,13]] ∧
    prefixPredecessors [1,16,11,3,17,14,14,13] = [] ∧
    prefixPredecessors [7,6,7,17,11,2,6,2] = [[3,13,3,8,15,10,12,10]] ∧
    prefixPredecessors [3,13,3,8,15,10,12,10] = [[1,16,11,3,17,14,15,14]] ∧
    prefixPredecessors [7,6,7,17,11,2,6,7] = [[3,13,3,8,15,10,12,13]] ∧
    prefixPredecessors [3,13,3,8,15,10,12,13] = [[1,16,11,3,17,14,15,16]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [1,16,11,3,17,14,15,16] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,11,12] = [[3,13,3,8,15,12,15,5]] ∧
    prefixPredecessors [3,13,3,8,15,12,15,5] = [[1,16,11,3,17,15,17,2]] ∧
    prefixPredecessors [1,16,11,3,17,15,17,2] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,11,16] = [[3,13,3,8,15,12,15,7]] ∧
    prefixPredecessors [3,13,3,8,15,12,15,7] = [[1,16,11,3,17,15,17,3]] ∧
    prefixPredecessors [1,16,11,3,17,15,17,3] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,16,2] = [[3,13,3,8,15,12,17,10]] ∧
    prefixPredecessors [3,13,3,8,15,12,17,10] = [[1,16,11,3,17,15,18,4]] ∧
    prefixPredecessors [1,16,11,3,17,15,18,4] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,16,6] = [[3,13,3,8,15,12,17,12]] ∧
    prefixPredecessors [3,13,3,8,15,12,17,12] = [[1,16,11,3,17,15,18,5]] ∧
    prefixPredecessors [7,6,7,17,15,12,1,2] = [[3,13,3,8,17,15,10,0]] ∧
    prefixPredecessors [3,13,3,8,17,15,10,0] = [[1,16,11,3,18,17,4,10]] ∧
    prefixPredecessors [1,16,11,3,18,17,4,10] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,1,7] = [[3,13,3,8,17,15,10,3]] ∧
    prefixPredecessors [3,13,3,8,17,15,10,3] = [[1,16,11,3,18,17,4,11]] ∧
    prefixPredecessors [1,16,11,3,18,17,4,11] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,5,12] = [[3,13,3,8,17,15,12,5]] ∧
    prefixPredecessors [3,13,3,8,17,15,12,5] = [[1,16,11,3,18,17,5,12]] ∧
    prefixPredecessors [7,6,7,17,15,12,5,17] = [[3,13,3,8,17,15,12,8]] ∧
    prefixPredecessors [3,13,3,8,17,15,12,8] = [[1,16,11,3,18,17,5,14]] ∧
    prefixPredecessors [7,6,7,17,15,16,11,2] = [[3,13,3,8,17,17,15,0]] ∧
    prefixPredecessors [3,13,3,8,17,17,15,0] = [[1,16,11,3,18,18,7,0]] ∧
    prefixPredecessors [1,16,11,3,18,18,7,0] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,11,6] = [[3,13,3,8,17,17,15,2]] ∧
    prefixPredecessors [3,13,3,8,17,17,15,2] = [[1,16,11,3,18,18,7,1]] ∧
    prefixPredecessors [1,16,11,3,18,18,7,1] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,15,12] = [[3,13,3,8,17,17,17,5]] ∧
    prefixPredecessors [3,13,3,8,17,17,17,5] = [[1,16,11,3,18,18,8,2]] ∧
    prefixPredecessors [7,6,7,17,15,16,15,16] = [[3,13,3,8,17,17,17,7]] ∧
    prefixPredecessors [3,13,3,8,17,17,17,7] = [[1,16,11,3,18,18,8,3]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_04 :
    prefixPredecessors [1,7,3,7,18,6,6,16] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,3,11] = [] ∧
    prefixPredecessors [1,7,4,12,15,11,8,0] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,3,12] = [] ∧
    prefixPredecessors [1,7,4,12,15,11,8,2] = [] ∧
    prefixPredecessors [1,7,4,12,15,11,8,4] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,0,16] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,10,15] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,5,5] = [] ∧
    prefixPredecessors [1,7,3,7,18,6,5,15] = [] ∧
    prefixPredecessors [1,7,4,12,15,11,8,1] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,0,17] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,10,16] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,5,7] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,14,4] = [[3,10,16,0,15,17,16,11]] ∧
    prefixPredecessors [3,10,16,0,15,17,16,11] = [[1,15,7,10,7,8,18,5]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,5] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,14,9] = [[3,10,16,0,15,17,16,14]] ∧
    prefixPredecessors [3,10,16,0,15,17,16,14] = [[1,15,7,10,7,8,18,6]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,6] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,9,9] = [[3,10,16,0,18,2,9,9],[3,10,16,0,18,2,9,14],[3,10,16,0,18,2,14,14]] ∧
    prefixPredecessors [3,10,16,0,18,2,9,9] = [[1,15,7,10,8,11,4,4],[1,15,7,10,8,11,9,4],[1,15,7,10,8,11,9,9]] ∧
    prefixPredecessors [1,15,7,10,8,11,4,4] = [] ∧
    prefixPredecessors [1,15,7,10,8,11,9,4] = [] ∧
    prefixPredecessors [1,15,7,10,8,11,9,9] = [] ∧
    prefixPredecessors [3,10,16,0,18,2,9,14] = [[1,15,7,10,8,11,4,7],[1,15,7,10,8,11,9,6]] ∧
    prefixPredecessors [1,15,7,10,8,11,4,7] = [] ∧
    prefixPredecessors [1,15,7,10,8,11,9,6] = [] ∧
    prefixPredecessors [3,10,16,0,18,2,14,14] = [[1,15,7,10,8,11,6,17]] ∧
    prefixPredecessors [1,15,7,10,8,11,6,17] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,9,14] = [[3,10,16,0,18,2,9,17],[3,10,16,0,18,2,14,16]] ∧
    prefixPredecessors [3,10,16,0,18,2,9,17] = [[1,15,7,10,8,11,4,8],[1,15,7,10,8,11,9,8]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_05 :
    prefixPredecessors [1,15,7,10,8,11,4,8] = [] ∧
    prefixPredecessors [1,15,7,10,8,11,9,8] = [] ∧
    prefixPredecessors [3,10,16,0,18,2,14,16] = [[1,15,7,10,8,11,6,18]] ∧
    prefixPredecessors [1,15,7,10,8,11,6,18] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,14,14] = [[3,10,16,0,18,2,17,6]] ∧
    prefixPredecessors [3,10,16,0,18,2,17,6] = [[1,15,7,10,8,11,8,3]] ∧
    prefixPredecessors [1,15,7,10,8,11,8,3] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,4,4] = [[3,10,16,3,0,18,11,11]] ∧
    prefixPredecessors [3,10,16,3,0,18,11,11] = [[1,15,7,11,9,18,15,5]] ∧
    prefixPredecessors [1,15,7,11,9,18,15,5] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,9,4] = [[3,10,16,3,0,18,14,1]] ∧
    prefixPredecessors [3,10,16,3,0,18,14,1] = [[1,15,7,11,9,18,16,10]] ∧
    prefixPredecessors [1,15,7,11,9,18,16,10] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,9,9] = [[3,10,16,3,0,18,14,4],[3,10,16,3,0,18,14,9]] ∧
    prefixPredecessors [3,10,16,3,0,18,14,4] = [[1,15,7,11,9,18,16,11]] ∧
    prefixPredecessors [1,15,7,11,9,18,16,11] = [] ∧
    prefixPredecessors [3,10,16,3,0,18,14,9] = [[1,15,7,11,9,18,16,14]] ∧
    prefixPredecessors [1,15,7,11,9,18,16,14] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,4,9] = [[3,10,16,3,3,3,12,4],[3,10,16,3,3,3,12,9]] ∧
    prefixPredecessors [3,10,16,3,3,3,12,4] = [[1,15,7,11,11,1,6,2]] ∧
    prefixPredecessors [1,15,7,11,11,1,6,2] = [] ∧
    prefixPredecessors [3,10,16,3,3,3,12,9] = [[1,15,7,11,11,1,6,4]] ∧
    prefixPredecessors [1,15,7,11,11,1,6,4] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,4,14] = [[3,10,16,3,3,3,12,6]] ∧
    prefixPredecessors [3,10,16,3,3,3,12,6] = [[1,15,7,11,11,1,6,3]] ∧
    prefixPredecessors [1,15,7,11,11,1,6,3] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,9,9] = [[3,10,18,5,15,12,14,4],[3,10,18,5,15,12,14,9]] ∧
    prefixPredecessors [3,10,18,5,15,12,14,4] = [[1,15,8,12,17,5,17,1]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,1] = [] ∧
    prefixPredecessors [3,10,18,5,15,12,14,9] = [[1,15,8,12,17,5,17,4],[1,15,8,12,17,5,17,9]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,4] = [] ∧
    prefixPredecessors [1,15,8,12,17,5,17,9] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_06 :
    prefixPredecessors [7,1,17,12,11,6,9,14] = [[3,10,18,5,15,12,14,6]] ∧
    prefixPredecessors [3,10,18,5,15,12,14,6] = [[1,15,8,12,17,5,17,2]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,2] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,14,14] = [[3,10,18,5,15,12,16,16]] ∧
    prefixPredecessors [3,10,18,5,15,12,16,16] = [[1,15,8,12,17,5,18,7]] ∧
    prefixPredecessors [1,15,8,12,17,5,18,7] = [] ∧
    prefixPredecessors [7,1,17,12,15,16,14,4] = [[3,10,18,5,17,17,16,11]] ∧
    prefixPredecessors [3,10,18,5,17,17,16,11] = [[1,15,8,12,18,8,8,5]] ∧
    prefixPredecessors [1,15,8,12,18,8,8,5] = [] ∧
    prefixPredecessors [7,1,17,12,15,16,14,9] = [[3,10,18,5,17,17,16,14]] ∧
    prefixPredecessors [3,10,18,5,17,17,16,14] = [[1,15,8,12,18,8,8,7]] ∧
    prefixPredecessors [1,15,8,12,18,8,8,7] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,4,9] = [[3,10,18,8,0,13,11,14]] ∧
    prefixPredecessors [3,10,18,8,0,13,11,14] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,4,14] = [[3,10,18,8,0,13,11,16]] ∧
    prefixPredecessors [3,10,18,8,0,13,11,16] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,4,4] = [[3,10,18,8,2,18,11,11]] ∧
    prefixPredecessors [3,10,18,8,2,18,11,11] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,9,4] = [[3,10,18,8,2,18,14,1]] ∧
    prefixPredecessors [3,10,18,8,2,18,14,1] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,9,9] = [[3,10,18,8,2,18,14,4],[3,10,18,8,2,18,14,9]] ∧
    prefixPredecessors [3,10,18,8,2,18,14,4] = [] ∧
    prefixPredecessors [3,10,18,8,2,18,14,9] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,4,4] = [[3,13,1,1,10,18,1,12]] ∧
    prefixPredecessors [3,13,1,1,10,18,1,12] = [[1,16,10,0,5,9,0,16]] ∧
    prefixPredecessors [1,16,10,0,5,9,0,16] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,9,4] = [[3,13,1,1,10,18,4,2],[3,13,1,1,10,18,9,1]] ∧
    prefixPredecessors [3,13,1,1,10,18,4,2] = [[1,16,10,0,5,9,2,1]] ∧
    prefixPredecessors [1,16,10,0,5,9,2,1] = [] ∧
    prefixPredecessors [3,13,1,1,10,18,9,1] = [[1,16,10,0,5,9,4,10]] ∧
    prefixPredecessors [1,16,10,0,5,9,4,10] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,9,9] = [[3,13,1,1,10,18,4,4],[3,13,1,1,10,18,9,4],[3,13,1,1,10,18,9,9]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_07 :
    prefixPredecessors [3,13,1,1,10,18,4,4] = [[1,16,10,0,5,9,2,2]] ∧
    prefixPredecessors [1,16,10,0,5,9,2,2] = [] ∧
    prefixPredecessors [3,13,1,1,10,18,9,4] = [[1,16,10,0,5,9,4,12]] ∧
    prefixPredecessors [1,16,10,0,5,9,4,12] = [] ∧
    prefixPredecessors [3,13,1,1,10,18,9,9] = [[1,16,10,0,5,9,4,9],[1,16,10,0,5,9,4,14]] ∧
    prefixPredecessors [1,16,10,0,5,9,4,9] = [] ∧
    prefixPredecessors [1,16,10,0,5,9,4,14] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,4,9] = [[3,13,1,1,13,3,2,4]] ∧
    prefixPredecessors [3,13,1,1,13,3,2,4] = [[1,16,10,0,6,11,10,11]] ∧
    prefixPredecessors [1,16,10,0,6,11,10,11] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,4,14] = [[3,13,1,1,13,3,2,7]] ∧
    prefixPredecessors [3,13,1,1,13,3,2,7] = [[1,16,10,0,6,11,10,13]] ∧
    prefixPredecessors [1,16,10,0,6,11,10,13] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,14,4] = [[3,13,1,3,15,17,16,11]] ∧
    prefixPredecessors [3,13,1,3,15,17,16,11] = [[1,16,10,1,7,18,17,15]] ∧
    prefixPredecessors [1,16,10,1,7,18,17,15] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,14,9] = [[3,13,1,3,15,17,16,14]] ∧
    prefixPredecessors [3,13,1,3,15,17,16,14] = [[1,16,10,1,7,18,17,16]] ∧
    prefixPredecessors [1,16,10,1,7,18,17,16] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,9,9] = [[3,13,1,3,18,2,9,9],[3,13,1,3,18,2,9,14],[3,13,1,3,18,2,14,14]] ∧
    prefixPredecessors [3,13,1,3,18,2,9,9] = [[1,16,10,1,9,1,4,9],[1,16,10,1,9,1,4,14]] ∧
    prefixPredecessors [1,16,10,1,9,1,4,9] = [] ∧
    prefixPredecessors [1,16,10,1,9,1,4,14] = [] ∧
    prefixPredecessors [3,13,1,3,18,2,9,14] = [[1,16,10,1,9,1,4,17]] ∧
    prefixPredecessors [1,16,10,1,9,1,4,17] = [] ∧
    prefixPredecessors [3,13,1,3,18,2,14,14] = [[1,16,10,1,9,1,7,7]] ∧
    prefixPredecessors [1,16,10,1,9,1,7,7] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,9,14] = [[3,13,1,3,18,2,9,17],[3,13,1,3,18,2,14,16]] ∧
    prefixPredecessors [3,13,1,3,18,2,9,17] = [[1,16,10,1,9,1,4,18]] ∧
    prefixPredecessors [1,16,10,1,9,1,4,18] = [] ∧
    prefixPredecessors [3,13,1,3,18,2,14,16] = [[1,16,10,1,9,1,7,8]] ∧
    prefixPredecessors [1,16,10,1,9,1,7,8] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_08 :
    prefixPredecessors [7,6,3,7,16,6,14,14] = [[3,13,1,3,18,2,17,6]] ∧
    prefixPredecessors [3,13,1,3,18,2,17,6] = [[1,16,10,1,9,1,8,13]] ∧
    prefixPredecessors [1,16,10,1,9,1,8,13] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,4,9] = [[3,13,3,6,10,13,1,9],[3,13,3,6,10,13,1,14]] ∧
    prefixPredecessors [3,13,3,6,10,13,1,9] = [[1,16,11,2,15,6,0,9],[1,16,11,2,15,6,0,14]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,9] = [] ∧
    prefixPredecessors [1,16,11,2,15,6,0,14] = [] ∧
    prefixPredecessors [3,13,3,6,10,13,1,14] = [[1,16,11,2,15,6,0,17]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,17] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,4,14] = [[3,13,3,6,10,13,1,17]] ∧
    prefixPredecessors [3,13,3,6,10,13,1,17] = [[1,16,11,2,15,6,0,18]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,18] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,4,4] = [[3,13,3,6,12,18,1,12]] ∧
    prefixPredecessors [3,13,3,6,12,18,1,12] = [[1,16,11,2,16,8,10,15]] ∧
    prefixPredecessors [1,16,11,2,16,8,10,15] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,9,4] = [[3,13,3,6,12,18,4,2],[3,13,3,6,12,18,9,1]] ∧
    prefixPredecessors [3,13,3,6,12,18,4,2] = [[1,16,11,2,16,8,12,0]] ∧
    prefixPredecessors [1,16,11,2,16,8,12,0] = [] ∧
    prefixPredecessors [3,13,3,6,12,18,9,1] = [[1,16,11,2,16,8,9,10],[1,16,11,2,16,8,14,10]] ∧
    prefixPredecessors [1,16,11,2,16,8,9,10] = [] ∧
    prefixPredecessors [1,16,11,2,16,8,14,10] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,9,9] = [[3,13,3,6,12,18,4,4],[3,13,3,6,12,18,9,4],[3,13,3,6,12,18,9,9]] ∧
    prefixPredecessors [3,13,3,6,12,18,4,4] = [[1,16,11,2,16,8,12,1]] ∧
    prefixPredecessors [1,16,11,2,16,8,12,1] = [] ∧
    prefixPredecessors [3,13,3,6,12,18,9,4] = [[1,16,11,2,16,8,9,12],[1,16,11,2,16,8,14,11]] ∧
    prefixPredecessors [1,16,11,2,16,8,9,12] = [] ∧
    prefixPredecessors [1,16,11,2,16,8,14,11] = [] ∧
    prefixPredecessors [3,13,3,6,12,18,9,9] = [[1,16,11,2,16,8,9,9],[1,16,11,2,16,8,9,14],[1,16,11,2,16,8,14,14]] ∧
    prefixPredecessors [1,16,11,2,16,8,9,9] = [] ∧
    prefixPredecessors [1,16,11,2,16,8,9,14] = [] ∧
    prefixPredecessors [1,16,11,2,16,8,14,14] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,9,9] = [[3,13,3,8,15,12,14,4],[3,13,3,8,15,12,14,9]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_09 :
    prefixPredecessors [3,13,3,8,15,12,14,4] = [[1,16,11,3,17,15,16,11]] ∧
    prefixPredecessors [1,16,11,3,17,15,16,11] = [] ∧
    prefixPredecessors [3,13,3,8,15,12,14,9] = [[1,16,11,3,17,15,16,14]] ∧
    prefixPredecessors [1,16,11,3,17,15,16,14] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,9,14] = [[3,13,3,8,15,12,14,6]] ∧
    prefixPredecessors [3,13,3,8,15,12,14,6] = [[1,16,11,3,17,15,16,12]] ∧
    prefixPredecessors [1,16,11,3,17,15,16,12] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,14,14] = [[3,13,3,8,15,12,16,16]] ∧
    prefixPredecessors [3,13,3,8,15,12,16,16] = [[1,16,11,3,17,15,17,17]] ∧
    prefixPredecessors [1,16,11,3,17,15,17,17] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,14,4] = [[3,13,3,8,17,17,16,11]] ∧
    prefixPredecessors [3,13,3,8,17,17,16,11] = [[1,16,11,3,18,18,7,15]] ∧
    prefixPredecessors [1,16,11,3,18,18,7,15] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,14,9] = [[3,13,3,8,17,17,16,14]] ∧
    prefixPredecessors [3,13,3,8,17,17,16,14] = [[1,16,11,3,18,18,7,17]] ∧
    prefixPredecessors [1,16,11,3,18,18,7,17] = [] ∧
    prefixPredecessors [1,7,3,7,18,6,5,17] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,4,9] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,4,14] = [] ∧
    prefixPredecessors [10,4,1,6,8,7,1,4] = [[5,2,0,13,3,13,10,1]] ∧
    prefixPredecessors [5,2,0,13,3,13,10,1] = [] ∧
    prefixPredecessors [10,4,1,6,8,7,1,13] = [[5,2,0,13,3,13,10,6]] ∧
    prefixPredecessors [5,2,0,13,3,13,10,6] = [] ∧
    prefixPredecessors [10,4,1,6,8,7,10,4] = [[5,2,0,13,3,13,14,11]] ∧
    prefixPredecessors [5,2,0,13,3,13,14,11] = [] ∧
    prefixPredecessors [10,4,1,6,8,7,10,13] = [[5,2,0,13,3,13,14,16]] ∧
    prefixPredecessors [5,2,0,13,3,13,14,16] = [] ∧
    prefixPredecessors [10,4,1,6,8,16,1,4] = [[5,2,0,13,3,18,0,2]] ∧
    prefixPredecessors [5,2,0,13,3,18,0,2] = [] ∧
    prefixPredecessors [10,4,1,6,8,16,1,13] = [[5,2,0,13,3,18,0,6]] ∧
    prefixPredecessors [5,2,0,13,3,18,0,6] = [] ∧
    prefixPredecessors [10,4,1,6,8,16,10,4] = [[5,2,0,13,3,18,4,12]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_10 :
    prefixPredecessors [5,2,0,13,3,18,4,12] = [] ∧
    prefixPredecessors [10,4,1,6,8,16,10,13] = [[5,2,0,13,3,18,4,16]] ∧
    prefixPredecessors [5,2,0,13,3,18,4,16] = [] ∧
    prefixPredecessors [10,4,1,6,17,7,1,4] = [[5,2,0,13,8,3,10,11]] ∧
    prefixPredecessors [5,2,0,13,8,3,10,11] = [] ∧
    prefixPredecessors [10,4,1,6,17,7,1,13] = [[5,2,0,13,8,3,10,16]] ∧
    prefixPredecessors [5,2,0,13,8,3,10,16] = [] ∧
    prefixPredecessors [10,4,1,6,17,7,10,4] = [[5,2,0,13,8,3,15,1]] ∧
    prefixPredecessors [5,2,0,13,8,3,15,1] = [] ∧
    prefixPredecessors [10,4,1,6,17,7,10,13] = [[5,2,0,13,8,3,15,6]] ∧
    prefixPredecessors [5,2,0,13,8,3,15,6] = [] ∧
    prefixPredecessors [10,4,1,6,17,16,1,4] = [[5,2,0,13,8,8,0,12]] ∧
    prefixPredecessors [5,2,0,13,8,8,0,12] = [] ∧
    prefixPredecessors [10,4,1,6,17,16,1,13] = [[5,2,0,13,8,8,0,16]] ∧
    prefixPredecessors [5,2,0,13,8,8,0,16] = [] ∧
    prefixPredecessors [10,4,1,6,17,16,10,4] = [[5,2,0,13,8,8,5,2]] ∧
    prefixPredecessors [5,2,0,13,8,8,5,2] = [] ∧
    prefixPredecessors [10,4,1,6,17,16,10,13] = [[5,2,0,13,8,8,5,6]] ∧
    prefixPredecessors [5,2,0,13,8,8,5,6] = [] ∧
    prefixPredecessors [10,4,1,15,8,7,1,4] = [[5,2,0,17,13,13,0,2]] ∧
    prefixPredecessors [5,2,0,17,13,13,0,2] = [] ∧
    prefixPredecessors [10,4,1,15,8,7,1,13] = [[5,2,0,17,13,13,0,6]] ∧
    prefixPredecessors [5,2,0,17,13,13,0,6] = [] ∧
    prefixPredecessors [10,4,1,15,8,7,10,4] = [[5,2,0,17,13,13,4,12]] ∧
    prefixPredecessors [5,2,0,17,13,13,4,12] = [] ∧
    prefixPredecessors [10,4,1,15,8,7,10,13] = [[5,2,0,17,13,13,4,16]] ∧
    prefixPredecessors [5,2,0,17,13,13,4,16] = [] ∧
    prefixPredecessors [10,4,1,15,8,16,1,4] = [[5,2,0,17,13,17,10,1]] ∧
    prefixPredecessors [5,2,0,17,13,17,10,1] = [] ∧
    prefixPredecessors [10,4,1,15,8,16,1,13] = [[5,2,0,17,13,17,10,6]] ∧
    prefixPredecessors [5,2,0,17,13,17,10,6] = [] ∧
    prefixPredecessors [10,4,1,15,8,16,10,4] = [[5,2,0,17,13,17,14,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_11 :
    prefixPredecessors [5,2,0,17,13,17,14,11] = [] ∧
    prefixPredecessors [10,4,1,15,8,16,10,13] = [[5,2,0,17,13,17,14,16]] ∧
    prefixPredecessors [5,2,0,17,13,17,14,16] = [] ∧
    prefixPredecessors [10,4,1,15,17,7,1,4] = [[5,2,0,17,18,3,0,12]] ∧
    prefixPredecessors [5,2,0,17,18,3,0,12] = [] ∧
    prefixPredecessors [10,4,1,15,17,7,1,13] = [[5,2,0,17,18,3,0,16]] ∧
    prefixPredecessors [5,2,0,17,18,3,0,16] = [] ∧
    prefixPredecessors [10,4,1,15,17,7,10,4] = [[5,2,0,17,18,3,5,2]] ∧
    prefixPredecessors [5,2,0,17,18,3,5,2] = [] ∧
    prefixPredecessors [10,4,1,15,17,7,10,13] = [[5,2,0,17,18,3,5,6]] ∧
    prefixPredecessors [5,2,0,17,18,3,5,6] = [] ∧
    prefixPredecessors [10,4,1,15,17,16,1,4] = [[5,2,0,17,18,7,10,11]] ∧
    prefixPredecessors [5,2,0,17,18,7,10,11] = [] ∧
    prefixPredecessors [10,4,1,15,17,16,1,13] = [[5,2,0,17,18,7,10,16]] ∧
    prefixPredecessors [5,2,0,17,18,7,10,16] = [] ∧
    prefixPredecessors [10,4,1,15,17,16,10,4] = [[5,2,0,17,18,7,15,1]] ∧
    prefixPredecessors [5,2,0,17,18,7,15,1] = [] ∧
    prefixPredecessors [10,4,1,15,17,16,10,13] = [[5,2,0,17,18,7,15,6]] ∧
    prefixPredecessors [5,2,0,17,18,7,15,6] = [] ∧
    prefixPredecessors [10,4,10,6,8,7,1,4] = [[5,2,5,3,4,3,10,11],[9,14,5,1,7,0,1,3],[9,14,5,1,7,0,1,12],[9,14,5,1,7,0,10,3],[9,14,5,1,7,0,10,12],[9,14,5,1,16,0,1,3],[9,14,5,1,16,0,1,12],[9,14,5,1,16,0,10,3],[9,14,5,1,16,0,10,12],[9,14,5,1,16,9,10,3],[9,14,5,1,16,9,10,12],[9,14,5,10,7,0,1,3],[9,14,5,10,7,0,1,12],[9,14,5,10,7,0,10,3],[9,14,5,10,7,0,10,12],[9,14,5,10,16,0,1,3],[9,14,5,10,16,0,1,12],[9,14,5,10,16,0,10,3],[9,14,5,10,16,0,10,12],[9,14,5,10,16,9,10,3],[9,14,5,10,16,9,10,12],[9,14,14,1,7,0,1,3],[9,14,14,1,7,0,1,12],[9,14,14,1,7,0,10,3],[9,14,14,1,7,0,10,12],[9,14,14,1,16,0,1,3],[9,14,14,1,16,0,1,12],[9,14,14,1,16,0,10,3],[9,14,14,1,16,0,10,12],[9,14,14,1,16,9,10,3],[9,14,14,1,16,9,10,12],[9,14,14,10,7,0,1,3],[9,14,14,10,7,0,1,12],[9,14,14,10,7,0,10,3],[9,14,14,10,7,0,10,12],[9,14,14,10,16,0,1,3],[9,14,14,10,16,0,1,12],[9,14,14,10,16,0,10,3],[9,14,14,10,16,0,10,12],[9,14,14,10,16,9,10,3],[9,14,14,10,16,9,10,12]] ∧
    prefixPredecessors [5,2,5,3,4,3,10,11] = [[2,11,2,1,12,1,5,5]] ∧
    prefixPredecessors [2,11,2,1,12,1,5,5] = [[1,5,11,0,6,0,12,12]] ∧
    prefixPredecessors [1,5,11,0,6,0,12,12] = [] ∧
    prefixPredecessors [9,14,5,1,7,0,1,3] = [[4,17,2,0,13,9,10,1]] ∧
    prefixPredecessors [4,17,2,0,13,9,10,1] = [] ∧
    prefixPredecessors [9,14,5,1,7,0,1,12] = [[4,17,2,0,13,9,10,5]] ∧
    prefixPredecessors [4,17,2,0,13,9,10,5] = [] ∧
    prefixPredecessors [9,14,5,1,7,0,10,3] = [[4,17,2,0,13,9,14,11]] ∧
    prefixPredecessors [4,17,2,0,13,9,14,11] = [] ∧
    prefixPredecessors [9,14,5,1,7,0,10,12] = [[4,17,2,0,13,9,14,15]] ∧
    prefixPredecessors [4,17,2,0,13,9,14,15] = [] ∧
    prefixPredecessors [9,14,5,1,16,0,1,3] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_12 :
    prefixPredecessors [9,14,5,1,16,0,1,12] = [] ∧
    prefixPredecessors [9,14,5,1,16,0,10,3] = [] ∧
    prefixPredecessors [9,14,5,1,16,0,10,12] = [] ∧
    prefixPredecessors [9,14,5,1,16,9,10,3] = [[4,17,2,0,18,4,5,1],[4,17,2,0,18,9,4,11]] ∧
    prefixPredecessors [4,17,2,0,18,4,5,1] = [] ∧
    prefixPredecessors [4,17,2,0,18,9,4,11] = [] ∧
    prefixPredecessors [9,14,5,1,16,9,10,12] = [[4,17,2,0,18,4,5,6],[4,17,2,0,18,9,4,16]] ∧
    prefixPredecessors [4,17,2,0,18,4,5,6] = [] ∧
    prefixPredecessors [4,17,2,0,18,9,4,16] = [] ∧
    prefixPredecessors [9,14,5,10,7,0,1,3] = [[4,17,2,5,3,10,0,1]] ∧
    prefixPredecessors [4,17,2,5,3,10,0,1] = [] ∧
    prefixPredecessors [9,14,5,10,7,0,1,12] = [[4,17,2,5,3,10,0,6]] ∧
    prefixPredecessors [4,17,2,5,3,10,0,6] = [] ∧
    prefixPredecessors [9,14,5,10,7,0,10,3] = [[4,17,2,5,3,10,4,11]] ∧
    prefixPredecessors [4,17,2,5,3,10,4,11] = [[2,8,11,2,1,15,1,15]] ∧
    prefixPredecessors [2,8,11,2,1,15,1,15] = [[1,4,5,11,0,7,10,17]] ∧
    prefixPredecessors [1,4,5,11,0,7,10,17] = [] ∧
    prefixPredecessors [9,14,5,10,7,0,10,12] = [[4,17,2,5,3,10,4,16]] ∧
    prefixPredecessors [4,17,2,5,3,10,4,16] = [[2,8,11,2,1,15,1,18]] ∧
    prefixPredecessors [2,8,11,2,1,15,1,18] = [[1,4,5,11,0,7,10,18]] ∧
    prefixPredecessors [1,4,5,11,0,7,10,18] = [] ∧
    prefixPredecessors [9,14,5,10,16,0,1,3] = [[4,17,2,5,8,0,0,11]] ∧
    prefixPredecessors [4,17,2,5,8,0,0,11] = [[2,8,11,2,4,0,0,5]] ∧
    prefixPredecessors [2,8,11,2,4,0,0,5] = [] ∧
    prefixPredecessors [9,14,5,10,16,0,1,12] = [[4,17,2,5,8,0,0,16]] ∧
    prefixPredecessors [4,17,2,5,8,0,0,16] = [[2,8,11,2,4,0,0,8]] ∧
    prefixPredecessors [2,8,11,2,4,0,0,8] = [] ∧
    prefixPredecessors [9,14,5,10,16,0,10,3] = [[4,17,2,5,8,0,5,1]] ∧
    prefixPredecessors [4,17,2,5,8,0,5,1] = [[2,8,11,2,4,0,2,10]] ∧
    prefixPredecessors [2,8,11,2,4,0,2,10] = [[1,4,5,11,1,10,0,15]] ∧
    prefixPredecessors [1,4,5,11,1,10,0,15] = [] ∧
    prefixPredecessors [9,14,5,10,16,0,10,12] = [[4,17,2,5,8,0,5,6]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_13 :
    prefixPredecessors [4,17,2,5,8,0,5,6] = [[2,8,11,2,4,0,2,13]] ∧
    prefixPredecessors [2,8,11,2,4,0,2,13] = [[1,4,5,11,1,10,0,16]] ∧
    prefixPredecessors [1,4,5,11,1,10,0,16] = [] ∧
    prefixPredecessors [9,14,5,10,16,9,10,3] = [[4,17,2,5,8,4,15,1]] ∧
    prefixPredecessors [4,17,2,5,8,4,15,1] = [[2,8,11,2,4,2,7,10]] ∧
    prefixPredecessors [2,8,11,2,4,2,7,10] = [[1,4,5,11,1,11,3,5]] ∧
    prefixPredecessors [1,4,5,11,1,11,3,5] = [] ∧
    prefixPredecessors [9,14,5,10,16,9,10,12] = [[4,17,2,5,8,4,15,5]] ∧
    prefixPredecessors [4,17,2,5,8,4,15,5] = [[2,8,11,2,4,2,7,12]] ∧
    prefixPredecessors [2,8,11,2,4,2,7,12] = [[1,4,5,11,1,11,3,6]] ∧
    prefixPredecessors [1,4,5,11,1,11,3,6] = [] ∧
    prefixPredecessors [9,14,14,1,7,0,1,3] = [] ∧
    prefixPredecessors [9,14,14,1,7,0,1,12] = [] ∧
    prefixPredecessors [9,14,14,1,7,0,10,3] = [] ∧
    prefixPredecessors [9,14,14,1,7,0,10,12] = [] ∧
    prefixPredecessors [9,14,14,1,16,0,1,3] = [[4,17,6,10,17,9,10,1]] ∧
    prefixPredecessors [4,17,6,10,17,9,10,1] = [[2,8,13,4,18,14,4,10]] ∧
    prefixPredecessors [2,8,13,4,18,14,4,10] = [[1,4,6,12,8,17,1,15]] ∧
    prefixPredecessors [1,4,6,12,8,17,1,15] = [] ∧
    prefixPredecessors [9,14,14,1,16,0,1,12] = [[4,17,6,10,17,9,10,5]] ∧
    prefixPredecessors [4,17,6,10,17,9,10,5] = [[2,8,13,4,18,14,4,12]] ∧
    prefixPredecessors [2,8,13,4,18,14,4,12] = [[1,4,6,12,8,17,1,16]] ∧
    prefixPredecessors [1,4,6,12,8,17,1,16] = [] ∧
    prefixPredecessors [9,14,14,1,16,0,10,3] = [[4,17,6,10,17,9,14,11]] ∧
    prefixPredecessors [4,17,6,10,17,9,14,11] = [[2,8,13,4,18,14,6,15]] ∧
    prefixPredecessors [2,8,13,4,18,14,6,15] = [[1,4,6,12,8,17,2,17]] ∧
    prefixPredecessors [1,4,6,12,8,17,2,17] = [] ∧
    prefixPredecessors [9,14,14,1,16,0,10,12] = [[4,17,6,10,17,9,14,15]] ∧
    prefixPredecessors [4,17,6,10,17,9,14,15] = [[2,8,13,4,18,14,6,17]] ∧
    prefixPredecessors [2,8,13,4,18,14,6,17] = [[1,4,6,12,8,17,2,18]] ∧
    prefixPredecessors [1,4,6,12,8,17,2,18] = [] ∧
    prefixPredecessors [9,14,14,1,16,9,10,3] = [[4,17,6,10,17,14,4,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_14 :
    prefixPredecessors [4,17,6,10,17,14,4,11] = [[2,8,13,4,18,16,11,15]] ∧
    prefixPredecessors [2,8,13,4,18,16,11,15] = [[1,4,6,12,8,18,5,7]] ∧
    prefixPredecessors [1,4,6,12,8,18,5,7] = [] ∧
    prefixPredecessors [9,14,14,1,16,9,10,12] = [[4,17,6,10,17,14,4,16]] ∧
    prefixPredecessors [4,17,6,10,17,14,4,16] = [[2,8,13,4,18,16,11,17]] ∧
    prefixPredecessors [2,8,13,4,18,16,11,17] = [[1,4,6,12,8,18,5,8]] ∧
    prefixPredecessors [1,4,6,12,8,18,5,8] = [] ∧
    prefixPredecessors [9,14,14,10,7,0,1,3] = [[4,17,6,15,3,0,0,11]] ∧
    prefixPredecessors [4,17,6,15,3,0,0,11] = [] ∧
    prefixPredecessors [9,14,14,10,7,0,1,12] = [[4,17,6,15,3,0,0,16]] ∧
    prefixPredecessors [4,17,6,15,3,0,0,16] = [] ∧
    prefixPredecessors [9,14,14,10,7,0,10,3] = [[4,17,6,15,3,0,5,1]] ∧
    prefixPredecessors [4,17,6,15,3,0,5,1] = [[2,8,13,7,1,10,2,0]] ∧
    prefixPredecessors [2,8,13,7,1,10,2,0] = [] ∧
    prefixPredecessors [9,14,14,10,7,0,10,12] = [[4,17,6,15,3,0,5,6]] ∧
    prefixPredecessors [4,17,6,15,3,0,5,6] = [[2,8,13,7,1,10,2,3]] ∧
    prefixPredecessors [2,8,13,7,1,10,2,3] = [[1,4,6,13,10,4,11,1]] ∧
    prefixPredecessors [1,4,6,13,10,4,11,1] = [] ∧
    prefixPredecessors [9,14,14,10,16,0,1,3] = [[4,17,6,15,7,10,0,1]] ∧
    prefixPredecessors [4,17,6,15,7,10,0,1] = [] ∧
    prefixPredecessors [9,14,14,10,16,0,1,12] = [[4,17,6,15,7,10,0,6]] ∧
    prefixPredecessors [4,17,6,15,7,10,0,6] = [] ∧
    prefixPredecessors [9,14,14,10,16,0,10,3] = [[4,17,6,15,7,10,4,11]] ∧
    prefixPredecessors [4,17,6,15,7,10,4,11] = [[2,8,13,7,3,15,1,15]] ∧
    prefixPredecessors [2,8,13,7,3,15,1,15] = [[1,4,6,13,11,7,0,17]] ∧
    prefixPredecessors [1,4,6,13,11,7,0,17] = [] ∧
    prefixPredecessors [9,14,14,10,16,0,10,12] = [[4,17,6,15,7,10,4,16]] ∧
    prefixPredecessors [4,17,6,15,7,10,4,16] = [[2,8,13,7,3,15,1,18]] ∧
    prefixPredecessors [2,8,13,7,3,15,1,18] = [] ∧
    prefixPredecessors [9,14,14,10,16,9,10,3] = [[4,17,6,15,7,9,15,1],[4,17,6,15,7,14,14,11]] ∧
    prefixPredecessors [4,17,6,15,7,9,15,1] = [[2,8,13,7,3,9,17,10],[2,8,13,7,3,14,17,0]] ∧
    prefixPredecessors [2,8,13,7,3,9,17,10] = [[1,4,6,13,11,4,8,15],[1,4,6,13,11,9,8,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_15 :
    prefixPredecessors [1,4,6,13,11,4,8,15] = [] ∧
    prefixPredecessors [1,4,6,13,11,9,8,5] = [] ∧
    prefixPredecessors [2,8,13,7,3,14,17,0] = [[1,4,6,13,11,6,18,9]] ∧
    prefixPredecessors [1,4,6,13,11,6,18,9] = [] ∧
    prefixPredecessors [4,17,6,15,7,14,14,11] = [[2,8,13,7,3,17,6,15]] ∧
    prefixPredecessors [2,8,13,7,3,17,6,15] = [[1,4,6,13,11,8,3,7]] ∧
    prefixPredecessors [1,4,6,13,11,8,3,7] = [] ∧
    prefixPredecessors [9,14,14,10,16,9,10,12] = [[4,17,6,15,7,9,15,5],[4,17,6,15,7,14,14,15]] ∧
    prefixPredecessors [4,17,6,15,7,9,15,5] = [[2,8,13,7,3,9,17,12],[2,8,13,7,3,14,17,2]] ∧
    prefixPredecessors [2,8,13,7,3,9,17,12] = [[1,4,6,13,11,4,8,16],[1,4,6,13,11,9,8,6]] ∧
    prefixPredecessors [1,4,6,13,11,4,8,16] = [] ∧
    prefixPredecessors [1,4,6,13,11,9,8,6] = [] ∧
    prefixPredecessors [2,8,13,7,3,14,17,2] = [[1,4,6,13,11,6,18,10]] ∧
    prefixPredecessors [1,4,6,13,11,6,18,10] = [] ∧
    prefixPredecessors [4,17,6,15,7,14,14,15] = [[2,8,13,7,3,17,6,17]] ∧
    prefixPredecessors [2,8,13,7,3,17,6,17] = [[1,4,6,13,11,8,3,8]] ∧
    prefixPredecessors [1,4,6,13,11,8,3,8] = [] ∧
    prefixPredecessors [10,4,10,6,8,7,1,13] = [[5,2,5,3,4,3,10,16]] ∧
    prefixPredecessors [5,2,5,3,4,3,10,16] = [[2,11,2,1,12,1,5,8]] ∧
    prefixPredecessors [2,11,2,1,12,1,5,8] = [[1,5,11,0,6,0,12,13]] ∧
    prefixPredecessors [1,5,11,0,6,0,12,13] = [] ∧
    prefixPredecessors [10,4,10,6,8,7,10,4] = [[5,2,5,3,4,3,15,1],[9,14,5,1,7,0,9,14],[9,14,5,1,16,0,9,14],[9,14,5,10,7,0,9,14],[9,14,5,10,16,0,9,14],[9,14,14,1,7,0,9,14],[9,14,14,1,16,0,9,14],[9,14,14,10,7,0,9,14],[9,14,14,10,16,0,9,14]] ∧
    prefixPredecessors [5,2,5,3,4,3,15,1] = [[2,11,2,1,12,1,7,10]] ∧
    prefixPredecessors [2,11,2,1,12,1,7,10] = [[1,5,11,0,6,0,13,14]] ∧
    prefixPredecessors [1,5,11,0,6,0,13,14] = [] ∧
    prefixPredecessors [9,14,5,1,7,0,9,14] = [[4,17,2,0,13,9,14,6]] ∧
    prefixPredecessors [4,17,2,0,13,9,14,6] = [] ∧
    prefixPredecessors [9,14,5,1,16,0,9,14] = [] ∧
    prefixPredecessors [9,14,5,10,7,0,9,14] = [[4,17,2,5,3,10,4,7],[4,17,2,5,3,10,9,6]] ∧
    prefixPredecessors [4,17,2,5,3,10,4,7] = [[2,8,11,2,1,15,1,13]] ∧
    prefixPredecessors [2,8,11,2,1,15,1,13] = [[1,4,5,11,0,7,10,16]] ∧
    prefixPredecessors [1,4,5,11,0,7,10,16] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows10.rows_15

end Actual196CommonHeadEighteenThirdSavedRows10
