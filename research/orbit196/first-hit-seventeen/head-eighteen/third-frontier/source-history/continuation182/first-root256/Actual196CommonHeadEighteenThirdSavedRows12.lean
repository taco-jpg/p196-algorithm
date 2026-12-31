import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from a saved local first-head18 continuation.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows12

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [3,6,12,3,5,17,0,15] = [[1,13,5,11,12,8,0,7]] ∧
    prefixPredecessors [1,13,5,11,12,8,0,7] = [] ∧
    prefixPredecessors [3,6,9,13,10,6,16,4] = [[1,13,4,6,15,2,18,1],[1,13,9,6,5,3,8,2]] ∧
    prefixPredecessors [1,13,4,6,15,2,18,1] = [] ∧
    prefixPredecessors [1,13,9,6,5,3,8,2] = [] ∧
    prefixPredecessors [3,6,9,13,10,6,16,9] = [[1,13,4,6,15,2,18,4],[1,13,4,6,15,2,18,9],[1,13,9,6,5,3,8,4]] ∧
    prefixPredecessors [1,13,4,6,15,2,18,4] = [] ∧
    prefixPredecessors [1,13,4,6,15,2,18,9] = [] ∧
    prefixPredecessors [1,13,9,6,5,3,8,4] = [] ∧
    prefixPredecessors [3,6,14,13,0,7,6,4] = [[1,13,6,16,9,13,2,12]] ∧
    prefixPredecessors [1,13,6,16,9,13,2,12] = [] ∧
    prefixPredecessors [3,6,9,13,12,14,1,0] = [[1,13,4,6,16,6,10,9],[1,13,9,6,6,7,0,10]] ∧
    prefixPredecessors [1,13,4,6,16,6,10,9] = [] ∧
    prefixPredecessors [1,13,9,6,6,7,0,10] = [] ∧
    prefixPredecessors [3,6,14,13,2,9,11,9] = [[1,13,6,16,10,14,5,4]] ∧
    prefixPredecessors [1,13,6,16,10,14,5,4] = [] ∧
    prefixPredecessors [3,6,12,3,8,4,8,9] = [[1,13,5,11,13,11,13,14]] ∧
    prefixPredecessors [1,13,5,11,13,11,13,14] = [] ∧
    prefixPredecessors [3,6,12,3,8,4,8,14] = [[1,13,5,11,13,11,13,16]] ∧
    prefixPredecessors [1,13,5,11,13,11,13,16] = [] ∧
    prefixPredecessors [3,6,9,13,12,14,3,5] = [[1,13,4,6,16,6,11,12],[1,13,9,6,6,7,1,12]] ∧
    prefixPredecessors [1,13,4,6,16,6,11,12] = [] ∧
    prefixPredecessors [1,13,9,6,6,7,1,12] = [] ∧
    prefixPredecessors [3,6,14,13,2,9,13,14] = [[1,13,6,16,10,14,6,7]] ∧
    prefixPredecessors [1,13,6,16,10,14,6,7] = [] ∧
    prefixPredecessors [3,6,14,13,2,14,13,4] = [[1,13,6,16,10,16,16,1]] ∧
    prefixPredecessors [1,13,6,16,10,16,16,1] = [] ∧
    prefixPredecessors [15,7,2,5,1,17,9,0] = [[7,13,10,12,0,8,9,10],[7,13,10,12,0,8,14,9]] ∧
    prefixPredecessors [7,13,10,12,0,8,9,10] = [[3,16,14,15,9,13,14,4]] ∧
    prefixPredecessors [3,16,14,15,9,13,14,4] = [[1,18,6,17,14,6,7,2]] ∧
    prefixPredecessors [1,18,6,17,14,6,7,2] = [] ∧
    prefixPredecessors [7,13,10,12,0,8,14,9] = [[3,16,14,15,9,13,16,14]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [3,16,14,15,9,13,16,14] = [[1,18,6,17,14,6,8,7]] ∧
    prefixPredecessors [1,18,6,17,14,6,8,7] = [] ∧
    prefixPredecessors [15,7,2,5,10,17,9,0] = [] ∧
    prefixPredecessors [15,7,2,14,1,17,9,0] = [[7,13,10,16,10,8,4,10]] ∧
    prefixPredecessors [7,13,10,16,10,8,4,10] = [[3,16,14,17,14,13,11,14]] ∧
    prefixPredecessors [3,16,14,17,14,13,11,14] = [[1,18,6,18,16,16,5,7]] ∧
    prefixPredecessors [1,18,6,18,16,16,5,7] = [] ∧
    prefixPredecessors [15,7,2,14,10,17,9,0] = [[7,13,10,16,14,18,4,0]] ∧
    prefixPredecessors [7,13,10,16,14,18,4,0] = [[3,16,14,17,16,18,11,9]] ∧
    prefixPredecessors [3,16,14,17,16,18,11,9] = [[1,18,6,18,17,18,15,4],[1,18,6,18,17,18,15,9]] ∧
    prefixPredecessors [1,18,6,18,17,18,15,4] = [] ∧
    prefixPredecessors [1,18,6,18,17,18,15,9] = [] ∧
    prefixPredecessors [15,7,11,5,1,17,9,0] = [] ∧
    prefixPredecessors [15,7,11,5,10,17,9,0] = [[7,13,15,2,5,8,9,10],[7,13,15,2,5,8,14,9]] ∧
    prefixPredecessors [7,13,15,2,5,8,9,10] = [[3,16,17,0,12,13,14,4]] ∧
    prefixPredecessors [3,16,17,0,12,13,14,4] = [[1,18,8,0,6,6,17,1]] ∧
    prefixPredecessors [1,18,8,0,6,6,17,1] = [] ∧
    prefixPredecessors [7,13,15,2,5,8,14,9] = [[3,16,17,0,12,13,16,14]] ∧
    prefixPredecessors [3,16,17,0,12,13,16,14] = [[1,18,8,0,6,6,18,6]] ∧
    prefixPredecessors [1,18,8,0,6,6,18,6] = [] ∧
    prefixPredecessors [15,7,11,14,1,17,9,0] = [[7,13,15,6,10,18,4,0]] ∧
    prefixPredecessors [7,13,15,6,10,18,4,0] = [] ∧
    prefixPredecessors [15,7,11,14,10,17,9,0] = [[7,13,15,6,15,8,4,10]] ∧
    prefixPredecessors [7,13,15,6,15,8,4,10] = [[3,16,17,2,17,13,11,14]] ∧
    prefixPredecessors [3,16,17,2,17,13,11,14] = [[1,18,8,1,8,16,15,6]] ∧
    prefixPredecessors [1,18,8,1,8,16,15,6] = [] ∧
    prefixPredecessors [15,16,2,5,1,17,9,0] = [[7,18,0,12,10,8,4,10]] ∧
    prefixPredecessors [7,18,0,12,10,8,4,10] = [] ∧
    prefixPredecessors [15,16,2,5,10,17,9,0] = [[7,18,0,12,14,18,4,0]] ∧
    prefixPredecessors [7,18,0,12,14,18,4,0] = [] ∧
    prefixPredecessors [15,16,2,14,1,17,9,0] = [[7,18,0,17,0,8,9,10],[7,18,0,17,0,8,14,9]] ∧
    prefixPredecessors [7,18,0,17,0,8,9,10] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [7,18,0,17,0,8,14,9] = [] ∧
    prefixPredecessors [15,16,2,14,10,17,9,0] = [] ∧
    prefixPredecessors [15,16,11,5,1,17,9,0] = [[7,18,5,2,10,18,4,0]] ∧
    prefixPredecessors [7,18,5,2,10,18,4,0] = [] ∧
    prefixPredecessors [15,16,11,5,10,17,9,0] = [[7,18,5,2,15,8,4,10]] ∧
    prefixPredecessors [7,18,5,2,15,8,4,10] = [] ∧
    prefixPredecessors [15,16,11,14,1,17,9,0] = [] ∧
    prefixPredecessors [15,16,11,14,10,17,9,0] = [[7,18,5,7,5,8,9,10],[7,18,5,7,5,8,14,9]] ∧
    prefixPredecessors [7,18,5,7,5,8,9,10] = [] ∧
    prefixPredecessors [7,18,5,7,5,8,14,9] = [] ∧
    prefixPredecessors [3,6,12,3,8,4,8,17] = [[1,13,5,11,13,11,13,18]] ∧
    prefixPredecessors [1,13,5,11,13,11,13,18] = [] ∧
    prefixPredecessors [3,6,9,13,12,14,3,4] = [[1,13,4,6,16,6,11,11],[1,13,9,6,6,7,1,12]] ∧
    prefixPredecessors [1,13,4,6,16,6,11,11] = [] ∧
    prefixPredecessors [3,6,14,13,2,14,13,9] = [[1,13,6,16,10,16,16,4],[1,13,6,16,10,16,16,9]] ∧
    prefixPredecessors [1,13,6,16,10,16,16,4] = [] ∧
    prefixPredecessors [1,13,6,16,10,16,16,9] = [] ∧
    prefixPredecessors [15,7,2,5,1,17,9,9] = [[7,13,10,12,0,8,9,9],[7,13,10,12,0,8,9,14],[7,13,10,12,0,8,14,14]] ∧
    prefixPredecessors [7,13,10,12,0,8,9,9] = [[3,16,14,15,9,13,14,4],[3,16,14,15,9,13,14,9]] ∧
    prefixPredecessors [3,16,14,15,9,13,14,9] = [[1,18,6,17,14,6,7,4]] ∧
    prefixPredecessors [1,18,6,17,14,6,7,4] = [] ∧
    prefixPredecessors [7,13,10,12,0,8,9,14] = [[3,16,14,15,9,13,14,6]] ∧
    prefixPredecessors [3,16,14,15,9,13,14,6] = [[1,18,6,17,14,6,7,3]] ∧
    prefixPredecessors [1,18,6,17,14,6,7,3] = [] ∧
    prefixPredecessors [7,13,10,12,0,8,14,14] = [[3,16,14,15,9,13,16,16]] ∧
    prefixPredecessors [3,16,14,15,9,13,16,16] = [[1,18,6,17,14,6,8,8]] ∧
    prefixPredecessors [1,18,6,17,14,6,8,8] = [] ∧
    prefixPredecessors [15,7,2,5,10,17,9,9] = [[7,13,10,12,4,18,14,4],[7,13,10,12,4,18,14,9]] ∧
    prefixPredecessors [7,13,10,12,4,18,14,4] = [[3,16,14,15,11,18,16,11]] ∧
    prefixPredecessors [3,16,14,15,11,18,16,11] = [[1,18,6,17,15,8,18,5]] ∧
    prefixPredecessors [1,18,6,17,15,8,18,5] = [] ∧
    prefixPredecessors [7,13,10,12,4,18,14,9] = [[3,16,14,15,11,18,16,14]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [3,16,14,15,11,18,16,14] = [[1,18,6,17,15,8,18,6]] ∧
    prefixPredecessors [1,18,6,17,15,8,18,6] = [] ∧
    prefixPredecessors [15,7,2,14,1,17,9,9] = [[7,13,10,16,10,8,4,9],[7,13,10,16,10,8,4,14]] ∧
    prefixPredecessors [7,13,10,16,10,8,4,9] = [[3,16,14,17,14,13,11,14]] ∧
    prefixPredecessors [7,13,10,16,10,8,4,14] = [[3,16,14,17,14,13,11,16]] ∧
    prefixPredecessors [3,16,14,17,14,13,11,16] = [[1,18,6,18,16,16,5,8]] ∧
    prefixPredecessors [1,18,6,18,16,16,5,8] = [] ∧
    prefixPredecessors [15,7,2,14,10,17,9,9] = [[7,13,10,16,14,18,4,4],[7,13,10,16,14,18,9,4],[7,13,10,16,14,18,9,9]] ∧
    prefixPredecessors [7,13,10,16,14,18,4,4] = [[3,16,14,17,16,18,11,11]] ∧
    prefixPredecessors [3,16,14,17,16,18,11,11] = [[1,18,6,18,17,18,15,5]] ∧
    prefixPredecessors [1,18,6,18,17,18,15,5] = [] ∧
    prefixPredecessors [7,13,10,16,14,18,9,4] = [[3,16,14,17,16,18,14,1]] ∧
    prefixPredecessors [3,16,14,17,16,18,14,1] = [[1,18,6,18,17,18,16,10]] ∧
    prefixPredecessors [1,18,6,18,17,18,16,10] = [] ∧
    prefixPredecessors [7,13,10,16,14,18,9,9] = [[3,16,14,17,16,18,14,4],[3,16,14,17,16,18,14,9]] ∧
    prefixPredecessors [3,16,14,17,16,18,14,4] = [[1,18,6,18,17,18,16,11]] ∧
    prefixPredecessors [1,18,6,18,17,18,16,11] = [] ∧
    prefixPredecessors [3,16,14,17,16,18,14,9] = [[1,18,6,18,17,18,16,14]] ∧
    prefixPredecessors [1,18,6,18,17,18,16,14] = [] ∧
    prefixPredecessors [15,7,11,5,1,17,9,9] = [[7,13,15,2,0,18,14,4],[7,13,15,2,0,18,14,9]] ∧
    prefixPredecessors [7,13,15,2,0,18,14,4] = [[3,16,17,0,10,8,17,1]] ∧
    prefixPredecessors [3,16,17,0,10,8,17,1] = [[1,18,8,0,5,4,8,10]] ∧
    prefixPredecessors [1,18,8,0,5,4,8,10] = [] ∧
    prefixPredecessors [7,13,15,2,0,18,14,9] = [[3,16,17,0,10,8,17,4],[3,16,17,0,10,8,17,9]] ∧
    prefixPredecessors [3,16,17,0,10,8,17,4] = [[1,18,8,0,5,4,8,12]] ∧
    prefixPredecessors [1,18,8,0,5,4,8,12] = [] ∧
    prefixPredecessors [3,16,17,0,10,8,17,9] = [[1,18,8,0,5,4,8,9],[1,18,8,0,5,4,8,14]] ∧
    prefixPredecessors [1,18,8,0,5,4,8,9] = [] ∧
    prefixPredecessors [1,18,8,0,5,4,8,14] = [] ∧
    prefixPredecessors [15,7,11,5,10,17,9,9] = [[7,13,15,2,5,8,9,9],[7,13,15,2,5,8,9,14],[7,13,15,2,5,8,14,14]] ∧
    prefixPredecessors [7,13,15,2,5,8,9,9] = [[3,16,17,0,12,13,14,4],[3,16,17,0,12,13,14,9]] ∧
    prefixPredecessors [3,16,17,0,12,13,14,9] = [[1,18,8,0,6,6,17,4],[1,18,8,0,6,6,17,9]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_04 :
    prefixPredecessors [1,18,8,0,6,6,17,4] = [] ∧
    prefixPredecessors [1,18,8,0,6,6,17,9] = [] ∧
    prefixPredecessors [7,13,15,2,5,8,9,14] = [[3,16,17,0,12,13,14,6]] ∧
    prefixPredecessors [3,16,17,0,12,13,14,6] = [[1,18,8,0,6,6,17,2]] ∧
    prefixPredecessors [1,18,8,0,6,6,17,2] = [] ∧
    prefixPredecessors [7,13,15,2,5,8,14,14] = [[3,16,17,0,12,13,16,16]] ∧
    prefixPredecessors [3,16,17,0,12,13,16,16] = [[1,18,8,0,6,6,18,7]] ∧
    prefixPredecessors [1,18,8,0,6,6,18,7] = [] ∧
    prefixPredecessors [15,7,11,14,1,17,9,9] = [[7,13,15,6,10,18,4,4],[7,13,15,6,10,18,9,4],[7,13,15,6,10,18,9,9]] ∧
    prefixPredecessors [7,13,15,6,10,18,4,4] = [[3,16,17,2,15,8,12,1]] ∧
    prefixPredecessors [3,16,17,2,15,8,12,1] = [[1,18,8,1,7,14,5,10]] ∧
    prefixPredecessors [1,18,8,1,7,14,5,10] = [] ∧
    prefixPredecessors [7,13,15,6,10,18,9,4] = [[3,16,17,2,15,8,9,12],[3,16,17,2,15,8,14,11]] ∧
    prefixPredecessors [3,16,17,2,15,8,9,12] = [[1,18,8,1,7,14,4,6],[1,18,8,1,7,14,9,5]] ∧
    prefixPredecessors [1,18,8,1,7,14,4,6] = [] ∧
    prefixPredecessors [1,18,8,1,7,14,9,5] = [] ∧
    prefixPredecessors [3,16,17,2,15,8,14,11] = [[1,18,8,1,7,14,6,15]] ∧
    prefixPredecessors [1,18,8,1,7,14,6,15] = [] ∧
    prefixPredecessors [7,13,15,6,10,18,9,9] = [[3,16,17,2,15,8,9,9],[3,16,17,2,15,8,9,14],[3,16,17,2,15,8,14,14]] ∧
    prefixPredecessors [3,16,17,2,15,8,9,9] = [[1,18,8,1,7,14,4,4],[1,18,8,1,7,14,9,4],[1,18,8,1,7,14,9,9]] ∧
    prefixPredecessors [1,18,8,1,7,14,4,4] = [] ∧
    prefixPredecessors [1,18,8,1,7,14,9,4] = [] ∧
    prefixPredecessors [1,18,8,1,7,14,9,9] = [] ∧
    prefixPredecessors [3,16,17,2,15,8,9,14] = [[1,18,8,1,7,14,4,7],[1,18,8,1,7,14,9,6]] ∧
    prefixPredecessors [1,18,8,1,7,14,4,7] = [] ∧
    prefixPredecessors [1,18,8,1,7,14,9,6] = [] ∧
    prefixPredecessors [3,16,17,2,15,8,14,14] = [[1,18,8,1,7,14,6,17]] ∧
    prefixPredecessors [1,18,8,1,7,14,6,17] = [] ∧
    prefixPredecessors [15,7,11,14,10,17,9,9] = [[7,13,15,6,15,8,4,9],[7,13,15,6,15,8,4,14]] ∧
    prefixPredecessors [7,13,15,6,15,8,4,9] = [[3,16,17,2,17,13,11,14]] ∧
    prefixPredecessors [7,13,15,6,15,8,4,14] = [[3,16,17,2,17,13,11,16]] ∧
    prefixPredecessors [3,16,17,2,17,13,11,16] = [[1,18,8,1,8,16,15,7]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_05 :
    prefixPredecessors [1,18,8,1,8,16,15,7] = [] ∧
    prefixPredecessors [15,16,2,5,1,17,9,9] = [[7,18,0,12,10,8,4,9],[7,18,0,12,10,8,4,14]] ∧
    prefixPredecessors [7,18,0,12,10,8,4,9] = [] ∧
    prefixPredecessors [7,18,0,12,10,8,4,14] = [] ∧
    prefixPredecessors [15,16,2,5,10,17,9,9] = [[7,18,0,12,14,18,4,4],[7,18,0,12,14,18,9,4],[7,18,0,12,14,18,9,9]] ∧
    prefixPredecessors [7,18,0,12,14,18,4,4] = [] ∧
    prefixPredecessors [7,18,0,12,14,18,9,4] = [] ∧
    prefixPredecessors [7,18,0,12,14,18,9,9] = [] ∧
    prefixPredecessors [15,16,2,14,1,17,9,9] = [[7,18,0,17,0,8,9,9],[7,18,0,17,0,8,9,14],[7,18,0,17,0,8,14,14]] ∧
    prefixPredecessors [7,18,0,17,0,8,9,9] = [] ∧
    prefixPredecessors [7,18,0,17,0,8,9,14] = [] ∧
    prefixPredecessors [7,18,0,17,0,8,14,14] = [] ∧
    prefixPredecessors [15,16,2,14,10,17,9,9] = [[7,18,0,17,4,18,14,4],[7,18,0,17,4,18,14,9]] ∧
    prefixPredecessors [7,18,0,17,4,18,14,4] = [] ∧
    prefixPredecessors [7,18,0,17,4,18,14,9] = [] ∧
    prefixPredecessors [15,16,11,5,1,17,9,9] = [[7,18,5,2,10,18,4,4],[7,18,5,2,10,18,9,4],[7,18,5,2,10,18,9,9]] ∧
    prefixPredecessors [7,18,5,2,10,18,4,4] = [] ∧
    prefixPredecessors [7,18,5,2,10,18,9,4] = [] ∧
    prefixPredecessors [7,18,5,2,10,18,9,9] = [] ∧
    prefixPredecessors [15,16,11,5,10,17,9,9] = [[7,18,5,2,15,8,4,9],[7,18,5,2,15,8,4,14]] ∧
    prefixPredecessors [7,18,5,2,15,8,4,9] = [] ∧
    prefixPredecessors [7,18,5,2,15,8,4,14] = [] ∧
    prefixPredecessors [15,16,11,14,1,17,9,9] = [[7,18,5,7,0,18,14,4],[7,18,5,7,0,18,14,9]] ∧
    prefixPredecessors [7,18,5,7,0,18,14,4] = [] ∧
    prefixPredecessors [7,18,5,7,0,18,14,9] = [] ∧
    prefixPredecessors [15,16,11,14,10,17,9,9] = [[7,18,5,7,5,8,9,9],[7,18,5,7,5,8,9,14],[7,18,5,7,5,8,14,14]] ∧
    prefixPredecessors [7,18,5,7,5,8,9,9] = [] ∧
    prefixPredecessors [7,18,5,7,5,8,9,14] = [] ∧
    prefixPredecessors [7,18,5,7,5,8,14,14] = [] ∧
    prefixPredecessors [3,6,9,13,12,14,3,7] = [[1,13,4,6,16,6,11,13],[1,13,9,6,6,7,1,13]] ∧
    prefixPredecessors [1,13,4,6,16,6,11,13] = [] ∧
    prefixPredecessors [1,13,9,6,6,7,1,13] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_06 :
    prefixPredecessors [3,6,14,13,2,9,13,16] = [[1,13,6,16,10,14,6,8]] ∧
    prefixPredecessors [1,13,6,16,10,14,6,8] = [] ∧
    prefixPredecessors [3,6,14,13,2,14,13,6] = [[1,13,6,16,10,16,16,2]] ∧
    prefixPredecessors [1,13,6,16,10,16,16,2] = [] ∧
    prefixPredecessors [15,7,2,5,1,17,9,4] = [[7,13,10,12,0,8,9,12],[7,13,10,12,0,8,14,11]] ∧
    prefixPredecessors [7,13,10,12,0,8,9,12] = [[3,16,14,15,9,13,14,5]] ∧
    prefixPredecessors [3,16,14,15,9,13,14,5] = [[1,18,6,17,14,6,7,2]] ∧
    prefixPredecessors [7,13,10,12,0,8,14,11] = [[3,16,14,15,9,13,16,15]] ∧
    prefixPredecessors [3,16,14,15,9,13,16,15] = [[1,18,6,17,14,6,8,7]] ∧
    prefixPredecessors [15,7,2,5,10,17,9,4] = [[7,13,10,12,4,18,14,1]] ∧
    prefixPredecessors [7,13,10,12,4,18,14,1] = [[3,16,14,15,11,18,16,10]] ∧
    prefixPredecessors [3,16,14,15,11,18,16,10] = [[1,18,6,17,15,8,18,4]] ∧
    prefixPredecessors [1,18,6,17,15,8,18,4] = [] ∧
    prefixPredecessors [15,7,2,14,1,17,9,4] = [[7,13,10,16,10,8,4,12]] ∧
    prefixPredecessors [7,13,10,16,10,8,4,12] = [[3,16,14,17,14,13,11,15]] ∧
    prefixPredecessors [3,16,14,17,14,13,11,15] = [[1,18,6,18,16,16,5,7]] ∧
    prefixPredecessors [15,7,2,14,10,17,9,4] = [[7,13,10,16,14,18,4,2],[7,13,10,16,14,18,9,1]] ∧
    prefixPredecessors [7,13,10,16,14,18,4,2] = [[3,16,14,17,16,18,11,10]] ∧
    prefixPredecessors [3,16,14,17,16,18,11,10] = [[1,18,6,18,17,18,15,4]] ∧
    prefixPredecessors [7,13,10,16,14,18,9,1] = [[3,16,14,17,16,18,14,0]] ∧
    prefixPredecessors [3,16,14,17,16,18,14,0] = [[1,18,6,18,17,18,16,9]] ∧
    prefixPredecessors [1,18,6,18,17,18,16,9] = [] ∧
    prefixPredecessors [15,7,11,5,1,17,9,4] = [[7,13,15,2,0,18,14,1]] ∧
    prefixPredecessors [7,13,15,2,0,18,14,1] = [[3,16,17,0,10,8,17,0]] ∧
    prefixPredecessors [3,16,17,0,10,8,17,0] = [[1,18,8,0,5,4,8,10]] ∧
    prefixPredecessors [15,7,11,5,10,17,9,4] = [[7,13,15,2,5,8,9,12],[7,13,15,2,5,8,14,11]] ∧
    prefixPredecessors [7,13,15,2,5,8,9,12] = [[3,16,17,0,12,13,14,5]] ∧
    prefixPredecessors [3,16,17,0,12,13,14,5] = [[1,18,8,0,6,6,17,2]] ∧
    prefixPredecessors [7,13,15,2,5,8,14,11] = [[3,16,17,0,12,13,16,15]] ∧
    prefixPredecessors [3,16,17,0,12,13,16,15] = [[1,18,8,0,6,6,18,7]] ∧
    prefixPredecessors [15,7,11,14,1,17,9,4] = [[7,13,15,6,10,18,4,2],[7,13,15,6,10,18,9,1]] ∧
    prefixPredecessors [7,13,15,6,10,18,4,2] = [[3,16,17,2,15,8,12,0]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_07 :
    prefixPredecessors [3,16,17,2,15,8,12,0] = [[1,18,8,1,7,14,5,10]] ∧
    prefixPredecessors [7,13,15,6,10,18,9,1] = [[3,16,17,2,15,8,9,10],[3,16,17,2,15,8,14,10]] ∧
    prefixPredecessors [3,16,17,2,15,8,9,10] = [[1,18,8,1,7,14,4,5],[1,18,8,1,7,14,9,4]] ∧
    prefixPredecessors [1,18,8,1,7,14,4,5] = [] ∧
    prefixPredecessors [3,16,17,2,15,8,14,10] = [[1,18,8,1,7,14,6,15]] ∧
    prefixPredecessors [15,7,11,14,10,17,9,4] = [[7,13,15,6,15,8,4,12]] ∧
    prefixPredecessors [7,13,15,6,15,8,4,12] = [[3,16,17,2,17,13,11,15]] ∧
    prefixPredecessors [3,16,17,2,17,13,11,15] = [[1,18,8,1,8,16,15,7]] ∧
    prefixPredecessors [15,16,2,5,1,17,9,4] = [[7,18,0,12,10,8,4,12]] ∧
    prefixPredecessors [7,18,0,12,10,8,4,12] = [] ∧
    prefixPredecessors [15,16,2,5,10,17,9,4] = [[7,18,0,12,14,18,4,2],[7,18,0,12,14,18,9,1]] ∧
    prefixPredecessors [7,18,0,12,14,18,4,2] = [] ∧
    prefixPredecessors [7,18,0,12,14,18,9,1] = [] ∧
    prefixPredecessors [15,16,2,14,1,17,9,4] = [[7,18,0,17,0,8,9,12],[7,18,0,17,0,8,14,11]] ∧
    prefixPredecessors [7,18,0,17,0,8,9,12] = [] ∧
    prefixPredecessors [7,18,0,17,0,8,14,11] = [] ∧
    prefixPredecessors [15,16,2,14,10,17,9,4] = [[7,18,0,17,4,18,14,1]] ∧
    prefixPredecessors [7,18,0,17,4,18,14,1] = [] ∧
    prefixPredecessors [15,16,11,5,1,17,9,4] = [[7,18,5,2,10,18,4,2],[7,18,5,2,10,18,9,1]] ∧
    prefixPredecessors [7,18,5,2,10,18,4,2] = [] ∧
    prefixPredecessors [7,18,5,2,10,18,9,1] = [] ∧
    prefixPredecessors [15,16,11,5,10,17,9,4] = [[7,18,5,2,15,8,4,12]] ∧
    prefixPredecessors [7,18,5,2,15,8,4,12] = [] ∧
    prefixPredecessors [15,16,11,14,1,17,9,4] = [[7,18,5,7,0,18,14,1]] ∧
    prefixPredecessors [7,18,5,7,0,18,14,1] = [] ∧
    prefixPredecessors [15,16,11,14,10,17,9,4] = [[7,18,5,7,5,8,9,12],[7,18,5,7,5,8,14,11]] ∧
    prefixPredecessors [7,18,5,7,5,8,9,12] = [] ∧
    prefixPredecessors [7,18,5,7,5,8,14,11] = [] ∧
    prefixPredecessors [3,6,12,3,7,0,15,5] = [] ∧
    prefixPredecessors [6,13,9,7,4,2,0,13] = [[3,6,9,13,11,10,9,16]] ∧
    prefixPredecessors [3,6,9,13,11,10,9,16] = [[1,13,4,6,15,14,14,7],[1,13,9,6,5,15,4,8],[1,13,9,6,5,15,9,7]] ∧
    prefixPredecessors [1,13,4,6,15,14,14,7] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows12.rows_07

end Actual196CommonHeadEighteenThirdSavedRows12
