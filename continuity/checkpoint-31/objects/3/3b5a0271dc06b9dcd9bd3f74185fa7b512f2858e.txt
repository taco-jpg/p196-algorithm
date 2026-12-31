import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from a saved local third-head18 continuation.
Only newly evaluated rows appear here; no actual-orbit exclusion is inferred.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows11

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [4,17,2,5,3,10,9,6] = [[2,8,11,2,1,15,4,3],[2,8,11,2,1,15,9,2]] ∧
    prefixPredecessors [2,8,11,2,1,15,4,3] = [[1,4,5,11,0,7,12,1]] ∧
    prefixPredecessors [1,4,5,11,0,7,12,1] = [] ∧
    prefixPredecessors [2,8,11,2,1,15,9,2] = [[1,4,5,11,0,7,9,11],[1,4,5,11,0,7,14,10]] ∧
    prefixPredecessors [1,4,5,11,0,7,9,11] = [] ∧
    prefixPredecessors [1,4,5,11,0,7,14,10] = [] ∧
    prefixPredecessors [9,14,5,10,16,0,9,14] = [[4,17,2,5,8,0,4,17]] ∧
    prefixPredecessors [4,17,2,5,8,0,4,17] = [[2,8,11,2,4,0,2,8]] ∧
    prefixPredecessors [2,8,11,2,4,0,2,8] = [[1,4,5,11,1,10,0,14]] ∧
    prefixPredecessors [1,4,5,11,1,10,0,14] = [] ∧
    prefixPredecessors [9,14,14,1,7,0,9,14] = [] ∧
    prefixPredecessors [9,14,14,1,16,0,9,14] = [[4,17,6,10,17,9,14,6]] ∧
    prefixPredecessors [4,17,6,10,17,9,14,6] = [[2,8,13,4,18,14,6,13]] ∧
    prefixPredecessors [2,8,13,4,18,14,6,13] = [[1,4,6,12,8,17,2,16]] ∧
    prefixPredecessors [1,4,6,12,8,17,2,16] = [] ∧
    prefixPredecessors [9,14,14,10,7,0,9,14] = [[4,17,6,15,3,0,4,17]] ∧
    prefixPredecessors [4,17,6,15,3,0,4,17] = [[2,8,13,7,1,10,1,18]] ∧
    prefixPredecessors [2,8,13,7,1,10,1,18] = [[1,4,6,13,10,4,10,18]] ∧
    prefixPredecessors [1,4,6,13,10,4,10,18] = [] ∧
    prefixPredecessors [9,14,14,10,16,0,9,14] = [[4,17,6,15,7,10,4,7],[4,17,6,15,7,10,9,6]] ∧
    prefixPredecessors [4,17,6,15,7,10,4,7] = [[2,8,13,7,3,15,1,13]] ∧
    prefixPredecessors [2,8,13,7,3,15,1,13] = [[1,4,6,13,11,7,0,16]] ∧
    prefixPredecessors [1,4,6,13,11,7,0,16] = [] ∧
    prefixPredecessors [4,17,6,15,7,10,9,6] = [[2,8,13,7,3,15,4,3],[2,8,13,7,3,15,9,2]] ∧
    prefixPredecessors [2,8,13,7,3,15,4,3] = [[1,4,6,13,11,7,2,1]] ∧
    prefixPredecessors [1,4,6,13,11,7,2,1] = [] ∧
    prefixPredecessors [2,8,13,7,3,15,9,2] = [[1,4,6,13,11,7,4,11]] ∧
    prefixPredecessors [1,4,6,13,11,7,4,11] = [] ∧
    prefixPredecessors [10,4,10,6,8,7,10,13] = [[5,2,5,3,4,3,15,6]] ∧
    prefixPredecessors [5,2,5,3,4,3,15,6] = [[2,11,2,1,12,1,7,13]] ∧
    prefixPredecessors [2,11,2,1,12,1,7,13] = [[1,5,11,0,6,0,13,16]] ∧
    prefixPredecessors [1,5,11,0,6,0,13,16] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [10,4,10,6,8,16,1,4] = [[5,2,5,3,4,8,0,12]] ∧
    prefixPredecessors [5,2,5,3,4,8,0,12] = [[2,11,2,1,12,3,10,5]] ∧
    prefixPredecessors [2,11,2,1,12,3,10,5] = [[1,5,11,0,6,1,15,2]] ∧
    prefixPredecessors [1,5,11,0,6,1,15,2] = [] ∧
    prefixPredecessors [10,4,10,6,8,16,1,13] = [[5,2,5,3,4,8,0,16]] ∧
    prefixPredecessors [5,2,5,3,4,8,0,16] = [[2,11,2,1,12,3,10,7]] ∧
    prefixPredecessors [2,11,2,1,12,3,10,7] = [[1,5,11,0,6,1,15,3]] ∧
    prefixPredecessors [1,5,11,0,6,1,15,3] = [] ∧
    prefixPredecessors [10,4,10,6,8,16,10,4] = [[5,2,5,3,4,8,5,2],[9,14,5,1,7,9,1,3],[9,14,5,1,7,9,1,12],[9,14,5,1,7,18,1,3],[9,14,5,1,7,18,1,12],[9,14,5,1,7,18,10,3],[9,14,5,1,7,18,10,12],[9,14,5,1,16,18,1,3],[9,14,5,1,16,18,1,12],[9,14,5,1,16,18,10,3],[9,14,5,1,16,18,10,12],[9,14,5,10,7,9,1,3],[9,14,5,10,7,9,1,12],[9,14,5,10,7,18,1,3],[9,14,5,10,7,18,1,12],[9,14,5,10,7,18,10,3],[9,14,5,10,7,18,10,12],[9,14,5,10,16,18,1,3],[9,14,5,10,16,18,1,12],[9,14,5,10,16,18,10,3],[9,14,5,10,16,18,10,12],[9,14,14,1,7,9,1,3],[9,14,14,1,7,9,1,12],[9,14,14,1,7,18,1,3],[9,14,14,1,7,18,1,12],[9,14,14,1,7,18,10,3],[9,14,14,1,7,18,10,12],[9,14,14,1,16,18,1,3],[9,14,14,1,16,18,1,12],[9,14,14,1,16,18,10,3],[9,14,14,1,16,18,10,12],[9,14,14,10,7,9,1,3],[9,14,14,10,7,9,1,12],[9,14,14,10,7,18,1,3],[9,14,14,10,7,18,1,12],[9,14,14,10,7,18,10,3],[9,14,14,10,7,18,10,12],[9,14,14,10,16,18,1,3],[9,14,14,10,16,18,1,12],[9,14,14,10,16,18,10,3],[9,14,14,10,16,18,10,12]] ∧
    prefixPredecessors [5,2,5,3,4,8,5,2] = [[2,11,2,1,12,3,12,10]] ∧
    prefixPredecessors [2,11,2,1,12,3,12,10] = [[1,5,11,0,6,1,16,4]] ∧
    prefixPredecessors [1,5,11,0,6,1,16,4] = [] ∧
    prefixPredecessors [9,14,5,1,7,9,1,3] = [[4,17,2,0,13,14,0,1]] ∧
    prefixPredecessors [4,17,2,0,13,14,0,1] = [] ∧
    prefixPredecessors [9,14,5,1,7,9,1,12] = [[4,17,2,0,13,14,0,6]] ∧
    prefixPredecessors [4,17,2,0,13,14,0,6] = [] ∧
    prefixPredecessors [9,14,5,1,7,18,1,3] = [[4,17,2,0,13,18,10,1]] ∧
    prefixPredecessors [4,17,2,0,13,18,10,1] = [] ∧
    prefixPredecessors [9,14,5,1,7,18,1,12] = [[4,17,2,0,13,18,10,5]] ∧
    prefixPredecessors [4,17,2,0,13,18,10,5] = [] ∧
    prefixPredecessors [9,14,5,1,7,18,10,3] = [[4,17,2,0,13,18,14,11]] ∧
    prefixPredecessors [4,17,2,0,13,18,14,11] = [] ∧
    prefixPredecessors [9,14,5,1,7,18,10,12] = [[4,17,2,0,13,18,14,15]] ∧
    prefixPredecessors [4,17,2,0,13,18,14,15] = [] ∧
    prefixPredecessors [9,14,5,1,16,18,1,3] = [[4,17,2,0,18,8,10,11]] ∧
    prefixPredecessors [4,17,2,0,18,8,10,11] = [] ∧
    prefixPredecessors [9,14,5,1,16,18,1,12] = [[4,17,2,0,18,8,10,15]] ∧
    prefixPredecessors [4,17,2,0,18,8,10,15] = [] ∧
    prefixPredecessors [9,14,5,1,16,18,10,3] = [[4,17,2,0,18,8,15,1]] ∧
    prefixPredecessors [4,17,2,0,18,8,15,1] = [] ∧
    prefixPredecessors [9,14,5,1,16,18,10,12] = [[4,17,2,0,18,8,15,5]] ∧
    prefixPredecessors [4,17,2,0,18,8,15,5] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [9,14,5,10,7,9,1,3] = [[4,17,2,5,3,9,10,11],[4,17,2,5,3,14,10,1],[18,5,0,9,17,1,0,3],[18,5,0,9,17,1,0,12],[18,5,0,9,17,10,0,3],[18,5,0,9,17,10,0,12],[18,5,0,9,17,10,9,12],[18,14,0,9,17,1,0,3],[18,14,0,9,17,1,0,12],[18,14,0,9,17,10,0,3],[18,14,0,9,17,10,0,12],[18,14,0,9,17,10,9,12]] ∧
    prefixPredecessors [4,17,2,5,3,9,10,11] = [[2,8,11,2,1,9,15,5],[2,8,11,2,1,14,14,15]] ∧
    prefixPredecessors [2,8,11,2,1,9,15,5] = [[1,4,5,11,0,4,17,12]] ∧
    prefixPredecessors [1,4,5,11,0,4,17,12] = [] ∧
    prefixPredecessors [2,8,11,2,1,14,14,15] = [[1,4,5,11,0,7,7,7]] ∧
    prefixPredecessors [1,4,5,11,0,7,7,7] = [] ∧
    prefixPredecessors [4,17,2,5,3,14,10,1] = [[2,8,11,2,1,17,4,10]] ∧
    prefixPredecessors [2,8,11,2,1,17,4,10] = [[1,4,5,11,0,8,12,4]] ∧
    prefixPredecessors [1,4,5,11,0,8,12,4] = [] ∧
    prefixPredecessors [18,5,0,9,17,1,0,3] = [[9,2,10,4,8,10,9,11],[9,2,10,9,8,0,10,1]] ∧
    prefixPredecessors [9,2,10,4,8,10,9,11] = [[4,11,4,12,3,15,4,5],[4,11,4,12,3,15,9,5]] ∧
    prefixPredecessors [4,11,4,12,3,15,4,5] = [[2,5,12,5,11,17,1,12]] ∧
    prefixPredecessors [2,5,12,5,11,17,1,12] = [[1,2,16,2,5,18,10,5]] ∧
    prefixPredecessors [1,2,16,2,5,18,10,5] = [] ∧
    prefixPredecessors [4,11,4,12,3,15,9,5] = [[2,5,12,5,11,17,4,2],[2,5,12,5,11,17,9,2]] ∧
    prefixPredecessors [2,5,12,5,11,17,4,2] = [[1,2,16,2,5,18,11,10]] ∧
    prefixPredecessors [1,2,16,2,5,18,11,10] = [] ∧
    prefixPredecessors [2,5,12,5,11,17,9,2] = [[1,2,16,2,5,18,14,0]] ∧
    prefixPredecessors [1,2,16,2,5,18,14,0] = [] ∧
    prefixPredecessors [9,2,10,9,8,0,10,1] = [[4,11,4,14,13,9,14,10]] ∧
    prefixPredecessors [4,11,4,14,13,9,14,10] = [[2,5,12,6,16,14,6,15]] ∧
    prefixPredecessors [2,5,12,6,16,14,6,15] = [[1,2,16,2,18,6,13,7]] ∧
    prefixPredecessors [1,2,16,2,18,6,13,7] = [] ∧
    prefixPredecessors [18,5,0,9,17,1,0,12] = [[9,2,10,4,8,10,9,15],[9,2,10,9,8,0,10,5]] ∧
    prefixPredecessors [9,2,10,4,8,10,9,15] = [[4,11,4,12,3,15,4,7],[4,11,4,12,3,15,9,7]] ∧
    prefixPredecessors [4,11,4,12,3,15,4,7] = [[2,5,12,5,11,17,1,13]] ∧
    prefixPredecessors [2,5,12,5,11,17,1,13] = [[1,2,16,2,5,18,10,6]] ∧
    prefixPredecessors [1,2,16,2,5,18,10,6] = [] ∧
    prefixPredecessors [4,11,4,12,3,15,9,7] = [[2,5,12,5,11,17,4,3],[2,5,12,5,11,17,9,3]] ∧
    prefixPredecessors [2,5,12,5,11,17,4,3] = [[1,2,16,2,5,18,11,11]] ∧
    prefixPredecessors [1,2,16,2,5,18,11,11] = [] ∧
    prefixPredecessors [2,5,12,5,11,17,9,3] = [[1,2,16,2,5,18,14,1]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [1,2,16,2,5,18,14,1] = [] ∧
    prefixPredecessors [9,2,10,9,8,0,10,5] = [[4,11,4,14,13,9,14,12]] ∧
    prefixPredecessors [4,11,4,14,13,9,14,12] = [[2,5,12,6,16,14,6,16]] ∧
    prefixPredecessors [2,5,12,6,16,14,6,16] = [[1,2,16,2,18,6,13,7]] ∧
    prefixPredecessors [18,5,0,9,17,10,0,3] = [[9,2,10,9,8,5,0,1]] ∧
    prefixPredecessors [9,2,10,9,8,5,0,1] = [[4,11,4,9,14,2,0,0]] ∧
    prefixPredecessors [4,11,4,9,14,2,0,0] = [[2,5,12,4,7,1,0,0]] ∧
    prefixPredecessors [2,5,12,4,7,1,0,0] = [] ∧
    prefixPredecessors [18,5,0,9,17,10,0,12] = [[9,2,10,9,8,5,0,6]] ∧
    prefixPredecessors [9,2,10,9,8,5,0,6] = [[4,11,4,9,14,2,0,3]] ∧
    prefixPredecessors [4,11,4,9,14,2,0,3] = [[2,5,12,4,7,1,0,1]] ∧
    prefixPredecessors [2,5,12,4,7,1,0,1] = [] ∧
    prefixPredecessors [18,5,0,9,17,10,9,12] = [[9,2,10,4,8,15,4,6],[9,2,10,4,8,15,9,5],[9,2,10,9,8,5,4,16]] ∧
    prefixPredecessors [9,2,10,4,8,15,4,6] = [[4,11,4,12,3,17,11,12]] ∧
    prefixPredecessors [4,11,4,12,3,17,11,12] = [[2,5,12,5,11,18,5,6]] ∧
    prefixPredecessors [2,5,12,5,11,18,5,6] = [] ∧
    prefixPredecessors [9,2,10,4,8,15,9,5] = [[4,11,4,12,3,17,14,2]] ∧
    prefixPredecessors [4,11,4,12,3,17,14,2] = [[2,5,12,5,11,18,6,11]] ∧
    prefixPredecessors [2,5,12,5,11,18,6,11] = [] ∧
    prefixPredecessors [9,2,10,9,8,5,4,16] = [[4,11,4,9,14,2,2,8],[4,11,4,14,13,12,1,18]] ∧
    prefixPredecessors [4,11,4,9,14,2,2,8] = [[2,5,12,4,7,1,1,4],[2,5,12,9,6,11,0,14]] ∧
    prefixPredecessors [2,5,12,4,7,1,1,4] = [[1,2,16,1,13,10,0,2]] ∧
    prefixPredecessors [1,2,16,1,13,10,0,2] = [] ∧
    prefixPredecessors [2,5,12,9,6,11,0,14] = [[1,2,16,4,3,5,10,6],[1,2,16,9,2,15,9,16]] ∧
    prefixPredecessors [1,2,16,4,3,5,10,6] = [] ∧
    prefixPredecessors [1,2,16,9,2,15,9,16] = [] ∧
    prefixPredecessors [4,11,4,14,13,12,1,18] = [[2,5,12,6,16,15,10,8]] ∧
    prefixPredecessors [2,5,12,6,16,15,10,8] = [[1,2,16,2,18,7,5,4]] ∧
    prefixPredecessors [1,2,16,2,18,7,5,4] = [] ∧
    prefixPredecessors [18,14,0,9,17,1,0,3] = [] ∧
    prefixPredecessors [18,14,0,9,17,1,0,12] = [] ∧
    prefixPredecessors [18,14,0,9,17,10,0,3] = [[9,7,0,4,18,14,9,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_04 :
    prefixPredecessors [9,7,0,4,18,14,9,11] = [[4,13,9,11,18,16,14,5]] ∧
    prefixPredecessors [4,13,9,11,18,16,14,5] = [[2,6,9,15,18,17,16,12],[2,6,14,15,8,18,6,12]] ∧
    prefixPredecessors [2,6,9,15,18,17,16,12] = [[1,3,4,17,18,18,7,16]] ∧
    prefixPredecessors [1,3,4,17,18,18,7,16] = [] ∧
    prefixPredecessors [2,6,14,15,8,18,6,12] = [[1,3,7,7,14,8,13,5]] ∧
    prefixPredecessors [1,3,7,7,14,8,13,5] = [] ∧
    prefixPredecessors [18,14,0,9,17,10,0,12] = [[9,7,0,4,18,14,9,15]] ∧
    prefixPredecessors [9,7,0,4,18,14,9,15] = [[4,13,9,11,18,16,14,7]] ∧
    prefixPredecessors [4,13,9,11,18,16,14,7] = [[2,6,9,15,18,17,16,13],[2,6,14,15,8,18,6,13]] ∧
    prefixPredecessors [2,6,9,15,18,17,16,13] = [[1,3,4,17,18,18,7,16]] ∧
    prefixPredecessors [2,6,14,15,8,18,6,13] = [[1,3,7,7,14,8,13,6]] ∧
    prefixPredecessors [1,3,7,7,14,8,13,6] = [] ∧
    prefixPredecessors [18,14,0,9,17,10,9,12] = [[9,7,0,4,18,14,14,5]] ∧
    prefixPredecessors [9,7,0,4,18,14,14,5] = [[4,13,9,11,18,16,16,12]] ∧
    prefixPredecessors [4,13,9,11,18,16,16,12] = [[2,6,9,15,18,17,17,15],[2,6,14,15,8,18,7,16]] ∧
    prefixPredecessors [2,6,9,15,18,17,17,15] = [[1,3,4,17,18,18,8,7]] ∧
    prefixPredecessors [1,3,4,17,18,18,8,7] = [] ∧
    prefixPredecessors [2,6,14,15,8,18,7,16] = [[1,3,7,7,14,8,13,17]] ∧
    prefixPredecessors [1,3,7,7,14,8,13,17] = [] ∧
    prefixPredecessors [9,14,5,10,7,9,1,12] = [[4,17,2,5,3,9,10,15],[4,17,2,5,3,14,10,5]] ∧
    prefixPredecessors [4,17,2,5,3,9,10,15] = [[2,8,11,2,1,9,15,7],[2,8,11,2,1,14,14,17]] ∧
    prefixPredecessors [2,8,11,2,1,9,15,7] = [[1,4,5,11,0,4,17,13]] ∧
    prefixPredecessors [1,4,5,11,0,4,17,13] = [] ∧
    prefixPredecessors [2,8,11,2,1,14,14,17] = [[1,4,5,11,0,7,7,8]] ∧
    prefixPredecessors [1,4,5,11,0,7,7,8] = [] ∧
    prefixPredecessors [4,17,2,5,3,14,10,5] = [[2,8,11,2,1,17,4,12]] ∧
    prefixPredecessors [2,8,11,2,1,17,4,12] = [[1,4,5,11,0,8,12,5]] ∧
    prefixPredecessors [1,4,5,11,0,8,12,5] = [] ∧
    prefixPredecessors [9,14,5,10,7,18,1,3] = [] ∧
    prefixPredecessors [9,14,5,10,7,18,1,12] = [] ∧
    prefixPredecessors [9,14,5,10,7,18,10,3] = [] ∧
    prefixPredecessors [9,14,5,10,7,18,10,12] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_05 :
    prefixPredecessors [9,14,5,10,16,18,1,3] = [[4,17,2,5,8,9,0,11]] ∧
    prefixPredecessors [4,17,2,5,8,9,0,11] = [[2,8,11,2,4,4,10,5]] ∧
    prefixPredecessors [2,8,11,2,4,4,10,5] = [[1,4,5,11,1,12,4,12]] ∧
    prefixPredecessors [1,4,5,11,1,12,4,12] = [] ∧
    prefixPredecessors [9,14,5,10,16,18,1,12] = [[4,17,2,5,8,9,0,16]] ∧
    prefixPredecessors [4,17,2,5,8,9,0,16] = [[2,8,11,2,4,4,10,7]] ∧
    prefixPredecessors [2,8,11,2,4,4,10,7] = [[1,4,5,11,1,12,4,13]] ∧
    prefixPredecessors [1,4,5,11,1,12,4,13] = [] ∧
    prefixPredecessors [9,14,5,10,16,18,10,3] = [[4,17,2,5,8,9,5,1]] ∧
    prefixPredecessors [4,17,2,5,8,9,5,1] = [[2,8,11,2,4,4,12,10]] ∧
    prefixPredecessors [2,8,11,2,4,4,12,10] = [[1,4,5,11,1,12,5,15]] ∧
    prefixPredecessors [1,4,5,11,1,12,5,15] = [] ∧
    prefixPredecessors [9,14,5,10,16,18,10,12] = [[4,17,2,5,8,9,5,6]] ∧
    prefixPredecessors [4,17,2,5,8,9,5,6] = [[2,8,11,2,4,4,12,12]] ∧
    prefixPredecessors [2,8,11,2,4,4,12,12] = [[1,4,5,11,1,12,5,16]] ∧
    prefixPredecessors [1,4,5,11,1,12,5,16] = [] ∧
    prefixPredecessors [9,14,14,1,7,9,1,3] = [[4,17,6,10,13,4,0,11],[4,17,6,10,13,9,0,1]] ∧
    prefixPredecessors [4,17,6,10,13,4,0,11] = [[2,8,13,4,16,11,9,15]] ∧
    prefixPredecessors [2,8,13,4,16,11,9,15] = [[1,4,6,12,7,15,14,7]] ∧
    prefixPredecessors [1,4,6,12,7,15,14,7] = [] ∧
    prefixPredecessors [4,17,6,10,13,9,0,1] = [] ∧
    prefixPredecessors [9,14,14,1,7,9,1,12] = [[4,17,6,10,13,4,0,16],[4,17,6,10,13,9,0,6]] ∧
    prefixPredecessors [4,17,6,10,13,4,0,16] = [[2,8,13,4,16,11,9,17]] ∧
    prefixPredecessors [2,8,13,4,16,11,9,17] = [[1,4,6,12,7,15,14,8]] ∧
    prefixPredecessors [1,4,6,12,7,15,14,8] = [] ∧
    prefixPredecessors [4,17,6,10,13,9,0,6] = [] ∧
    prefixPredecessors [9,14,14,1,7,18,1,3] = [[4,17,6,10,13,8,10,11]] ∧
    prefixPredecessors [4,17,6,10,13,8,10,11] = [[2,8,13,4,16,13,14,15]] ∧
    prefixPredecessors [2,8,13,4,16,13,14,15] = [[1,4,6,12,7,16,16,17]] ∧
    prefixPredecessors [1,4,6,12,7,16,16,17] = [] ∧
    prefixPredecessors [9,14,14,1,7,18,1,12] = [[4,17,6,10,13,8,10,15]] ∧
    prefixPredecessors [4,17,6,10,13,8,10,15] = [[2,8,13,4,16,13,14,17]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_06 :
    prefixPredecessors [2,8,13,4,16,13,14,17] = [[1,4,6,12,7,16,16,18]] ∧
    prefixPredecessors [1,4,6,12,7,16,16,18] = [] ∧
    prefixPredecessors [9,14,14,1,7,18,10,3] = [[4,17,6,10,13,8,15,1]] ∧
    prefixPredecessors [4,17,6,10,13,8,15,1] = [[2,8,13,4,16,13,17,0]] ∧
    prefixPredecessors [2,8,13,4,16,13,17,0] = [] ∧
    prefixPredecessors [9,14,14,1,7,18,10,12] = [[4,17,6,10,13,8,15,5]] ∧
    prefixPredecessors [4,17,6,10,13,8,15,5] = [[2,8,13,4,16,13,17,2]] ∧
    prefixPredecessors [2,8,13,4,16,13,17,2] = [[1,4,6,12,7,16,18,0]] ∧
    prefixPredecessors [1,4,6,12,7,16,18,0] = [] ∧
    prefixPredecessors [9,14,14,1,16,18,1,3] = [[4,17,6,10,17,18,10,1]] ∧
    prefixPredecessors [4,17,6,10,17,18,10,1] = [[2,8,13,4,18,18,14,10]] ∧
    prefixPredecessors [2,8,13,4,18,18,14,10] = [] ∧
    prefixPredecessors [9,14,14,1,16,18,1,12] = [[4,17,6,10,17,18,10,5]] ∧
    prefixPredecessors [4,17,6,10,17,18,10,5] = [[2,8,13,4,18,18,14,12]] ∧
    prefixPredecessors [2,8,13,4,18,18,14,12] = [] ∧
    prefixPredecessors [9,14,14,1,16,18,10,3] = [[4,17,6,10,17,18,14,11]] ∧
    prefixPredecessors [4,17,6,10,17,18,14,11] = [[2,8,13,4,18,18,16,15]] ∧
    prefixPredecessors [2,8,13,4,18,18,16,15] = [] ∧
    prefixPredecessors [9,14,14,1,16,18,10,12] = [[4,17,6,10,17,18,14,15]] ∧
    prefixPredecessors [4,17,6,10,17,18,14,15] = [[2,8,13,4,18,18,16,17]] ∧
    prefixPredecessors [2,8,13,4,18,18,16,17] = [] ∧
    prefixPredecessors [9,14,14,10,7,9,1,3] = [[4,17,6,15,3,4,10,11]] ∧
    prefixPredecessors [4,17,6,15,3,4,10,11] = [[2,8,13,7,1,12,4,15]] ∧
    prefixPredecessors [2,8,13,7,1,12,4,15] = [[1,4,6,13,10,5,12,7]] ∧
    prefixPredecessors [1,4,6,13,10,5,12,7] = [] ∧
    prefixPredecessors [9,14,14,10,7,9,1,12] = [[4,17,6,15,3,4,10,15]] ∧
    prefixPredecessors [4,17,6,15,3,4,10,15] = [[2,8,13,7,1,12,4,17]] ∧
    prefixPredecessors [2,8,13,7,1,12,4,17] = [[1,4,6,13,10,5,12,8]] ∧
    prefixPredecessors [1,4,6,13,10,5,12,8] = [] ∧
    prefixPredecessors [9,14,14,10,7,18,1,3] = [[4,17,6,15,3,9,0,11]] ∧
    prefixPredecessors [4,17,6,15,3,9,0,11] = [[2,8,13,7,1,9,10,5],[2,8,13,7,1,14,9,15]] ∧
    prefixPredecessors [2,8,13,7,1,9,10,5] = [[1,4,6,13,10,4,5,2],[1,4,6,13,10,9,4,12],[11,6,7,0,1,8,2,3],[11,6,7,0,1,8,2,12],[11,6,7,0,1,8,11,3],[11,6,7,0,1,8,11,12],[11,6,7,0,1,17,2,3],[11,6,7,0,1,17,2,12],[11,6,7,0,1,17,11,3],[11,6,7,0,1,17,11,12],[11,6,7,0,10,8,2,3],[11,6,7,0,10,8,2,12],[11,6,7,0,10,8,11,3],[11,6,7,0,10,8,11,12],[11,6,7,0,10,17,2,3],[11,6,7,0,10,17,2,12],[11,6,7,0,10,17,11,3],[11,6,7,0,10,17,11,12],[11,6,16,0,1,8,2,3],[11,6,16,0,1,8,2,12],[11,6,16,0,1,8,11,3],[11,6,16,0,1,8,11,12],[11,6,16,0,1,17,2,3],[11,6,16,0,1,17,2,12],[11,6,16,0,1,17,11,3],[11,6,16,0,1,17,11,12],[11,6,16,0,10,8,2,3],[11,6,16,0,10,8,2,12],[11,6,16,0,10,8,11,3],[11,6,16,0,10,8,11,12],[11,6,16,0,10,17,2,3],[11,6,16,0,10,17,2,12],[11,6,16,0,10,17,11,3],[11,6,16,0,10,17,11,12],[11,6,16,9,10,8,2,3],[11,6,16,9,10,8,2,12],[11,6,16,9,10,8,11,3],[11,6,16,9,10,8,11,12],[11,6,16,9,10,17,2,3],[11,6,16,9,10,17,2,12],[11,6,16,9,10,17,11,3],[11,6,16,9,10,17,11,12],[11,15,7,0,1,8,2,3],[11,15,7,0,1,8,2,12],[11,15,7,0,1,8,11,3],[11,15,7,0,1,8,11,12],[11,15,7,0,1,17,2,3],[11,15,7,0,1,17,2,12],[11,15,7,0,1,17,11,3],[11,15,7,0,1,17,11,12],[11,15,7,0,10,8,2,3],[11,15,7,0,10,8,2,12],[11,15,7,0,10,8,11,3],[11,15,7,0,10,8,11,12],[11,15,7,0,10,17,2,3],[11,15,7,0,10,17,2,12],[11,15,7,0,10,17,11,3],[11,15,7,0,10,17,11,12],[11,15,16,0,1,8,2,3],[11,15,16,0,1,8,2,12],[11,15,16,0,1,8,11,3],[11,15,16,0,1,8,11,12],[11,15,16,0,1,17,2,3],[11,15,16,0,1,17,2,12],[11,15,16,0,1,17,11,3],[11,15,16,0,1,17,11,12],[11,15,16,0,10,8,2,3],[11,15,16,0,10,8,2,12],[11,15,16,0,10,8,11,3],[11,15,16,0,10,8,11,12],[11,15,16,0,10,17,2,3],[11,15,16,0,10,17,2,12],[11,15,16,0,10,17,11,3],[11,15,16,0,10,17,11,12],[11,15,16,9,10,8,2,3],[11,15,16,9,10,8,2,12],[11,15,16,9,10,8,11,3],[11,15,16,9,10,8,11,12],[11,15,16,9,10,17,2,3],[11,15,16,9,10,17,2,12],[11,15,16,9,10,17,11,3],[11,15,16,9,10,17,11,12]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_07 :
    prefixPredecessors [1,4,6,13,10,4,5,2] = [] ∧
    prefixPredecessors [1,4,6,13,10,9,4,12] = [] ∧
    prefixPredecessors [11,6,7,0,1,8,2,3] = [[5,13,3,0,0,14,0,11]] ∧
    prefixPredecessors [5,13,3,0,0,14,0,11] = [] ∧
    prefixPredecessors [11,6,7,0,1,8,2,12] = [[5,13,3,0,0,14,0,16]] ∧
    prefixPredecessors [5,13,3,0,0,14,0,16] = [] ∧
    prefixPredecessors [11,6,7,0,1,8,11,3] = [[5,13,3,0,0,14,5,1]] ∧
    prefixPredecessors [5,13,3,0,0,14,5,1] = [] ∧
    prefixPredecessors [11,6,7,0,1,8,11,12] = [[5,13,3,0,0,14,5,6]] ∧
    prefixPredecessors [5,13,3,0,0,14,5,6] = [] ∧
    prefixPredecessors [11,6,7,0,1,17,2,3] = [[5,13,3,0,0,18,10,11]] ∧
    prefixPredecessors [5,13,3,0,0,18,10,11] = [] ∧
    prefixPredecessors [11,6,7,0,1,17,2,12] = [[5,13,3,0,0,18,10,15]] ∧
    prefixPredecessors [5,13,3,0,0,18,10,15] = [] ∧
    prefixPredecessors [11,6,7,0,1,17,11,3] = [[5,13,3,0,0,18,15,1]] ∧
    prefixPredecessors [5,13,3,0,0,18,15,1] = [] ∧
    prefixPredecessors [11,6,7,0,1,17,11,12] = [[5,13,3,0,0,18,15,5]] ∧
    prefixPredecessors [5,13,3,0,0,18,15,5] = [] ∧
    prefixPredecessors [11,6,7,0,10,8,2,3] = [[5,13,3,0,5,4,1,1]] ∧
    prefixPredecessors [5,13,3,0,5,4,1,1] = [] ∧
    prefixPredecessors [11,6,7,0,10,8,2,12] = [[5,13,3,0,5,4,1,6]] ∧
    prefixPredecessors [5,13,3,0,5,4,1,6] = [] ∧
    prefixPredecessors [11,6,7,0,10,8,11,3] = [[5,13,3,0,5,4,5,11]] ∧
    prefixPredecessors [5,13,3,0,5,4,5,11] = [] ∧
    prefixPredecessors [11,6,7,0,10,8,11,12] = [[5,13,3,0,5,4,5,16]] ∧
    prefixPredecessors [5,13,3,0,5,4,5,16] = [] ∧
    prefixPredecessors [11,6,7,0,10,17,2,3] = [[5,13,3,0,5,8,11,1]] ∧
    prefixPredecessors [5,13,3,0,5,8,11,1] = [] ∧
    prefixPredecessors [11,6,7,0,10,17,2,12] = [[5,13,3,0,5,8,11,5]] ∧
    prefixPredecessors [5,13,3,0,5,8,11,5] = [] ∧
    prefixPredecessors [11,6,7,0,10,17,11,3] = [[5,13,3,0,5,8,15,11]] ∧
    prefixPredecessors [5,13,3,0,5,8,15,11] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_08 :
    prefixPredecessors [11,6,7,0,10,17,11,12] = [[5,13,3,0,5,8,15,15]] ∧
    prefixPredecessors [5,13,3,0,5,8,15,15] = [] ∧
    prefixPredecessors [11,6,16,0,1,8,2,3] = [[5,13,7,10,0,4,1,1]] ∧
    prefixPredecessors [5,13,7,10,0,4,1,1] = [[2,16,13,4,10,1,10,10]] ∧
    prefixPredecessors [2,16,13,4,10,1,10,10] = [[1,8,6,12,4,10,14,14]] ∧
    prefixPredecessors [1,8,6,12,4,10,14,14] = [[10,16,9,2,2,8,6,8],[10,16,9,2,2,8,6,17],[10,16,9,2,2,8,15,8],[10,16,9,2,2,8,15,17],[10,16,9,2,2,17,6,8],[10,16,9,2,2,17,6,17],[10,16,9,2,2,17,15,8],[10,16,9,2,2,17,15,17],[10,16,9,2,11,8,6,8],[10,16,9,2,11,8,6,17],[10,16,9,2,11,8,15,8],[10,16,9,2,11,8,15,17],[10,16,9,2,11,17,6,8],[10,16,9,2,11,17,6,17],[10,16,9,2,11,17,15,8],[10,16,9,2,11,17,15,17]] ∧
    prefixPredecessors [10,16,9,2,2,8,6,8] = [[5,8,4,11,0,14,2,14]] ∧
    prefixPredecessors [5,8,4,11,0,14,2,14] = [[2,14,1,15,9,16,10,16]] ∧
    prefixPredecessors [2,14,1,15,9,16,10,16] = [[1,7,0,17,14,7,15,7]] ∧
    prefixPredecessors [1,7,0,17,14,7,15,7] = [] ∧
    prefixPredecessors [10,16,9,2,2,8,6,17] = [[5,8,4,11,0,14,2,18]] ∧
    prefixPredecessors [5,8,4,11,0,14,2,18] = [[2,14,1,15,9,16,10,18]] ∧
    prefixPredecessors [2,14,1,15,9,16,10,18] = [[1,7,0,17,14,7,15,8]] ∧
    prefixPredecessors [1,7,0,17,14,7,15,8] = [] ∧
    prefixPredecessors [10,16,9,2,2,8,15,8] = [[5,8,4,11,0,14,7,4]] ∧
    prefixPredecessors [5,8,4,11,0,14,7,4] = [[2,14,1,15,9,16,13,1]] ∧
    prefixPredecessors [2,14,1,15,9,16,13,1] = [[1,7,0,17,14,7,16,10]] ∧
    prefixPredecessors [1,7,0,17,14,7,16,10] = [] ∧
    prefixPredecessors [10,16,9,2,2,8,15,17] = [[5,8,4,11,0,14,7,8]] ∧
    prefixPredecessors [5,8,4,11,0,14,7,8] = [[2,14,1,15,9,16,13,3]] ∧
    prefixPredecessors [2,14,1,15,9,16,13,3] = [[1,7,0,17,14,7,16,11]] ∧
    prefixPredecessors [1,7,0,17,14,7,16,11] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,6,8] = [[5,8,4,11,0,18,12,13]] ∧
    prefixPredecessors [5,8,4,11,0,18,12,13] = [[2,14,1,15,9,18,15,16]] ∧
    prefixPredecessors [2,14,1,15,9,18,15,16] = [[1,7,0,17,14,8,17,17]] ∧
    prefixPredecessors [1,7,0,17,14,8,17,17] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,6,17] = [[5,8,4,11,0,18,12,18]] ∧
    prefixPredecessors [5,8,4,11,0,18,12,18] = [[2,14,1,15,9,18,15,18]] ∧
    prefixPredecessors [2,14,1,15,9,18,15,18] = [[1,7,0,17,14,8,17,18]] ∧
    prefixPredecessors [1,7,0,17,14,8,17,18] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,15,8] = [[5,8,4,11,0,18,17,3]] ∧
    prefixPredecessors [5,8,4,11,0,18,17,3] = [[2,14,1,15,9,18,18,1]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_09 :
    prefixPredecessors [2,14,1,15,9,18,18,1] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,15,17] = [[5,8,4,11,0,18,17,8]] ∧
    prefixPredecessors [5,8,4,11,0,18,17,8] = [[2,14,1,15,9,18,18,3]] ∧
    prefixPredecessors [2,14,1,15,9,18,18,3] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,6,8] = [[5,8,4,11,5,4,3,4]] ∧
    prefixPredecessors [5,8,4,11,5,4,3,4] = [[2,14,1,15,12,1,11,11]] ∧
    prefixPredecessors [2,14,1,15,12,1,11,11] = [[1,7,0,17,15,10,5,5]] ∧
    prefixPredecessors [1,7,0,17,15,10,5,5] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,6,17] = [[5,8,4,11,5,4,3,8]] ∧
    prefixPredecessors [5,8,4,11,5,4,3,8] = [[2,14,1,15,12,1,11,13]] ∧
    prefixPredecessors [2,14,1,15,12,1,11,13] = [[1,7,0,17,15,10,5,6]] ∧
    prefixPredecessors [1,7,0,17,15,10,5,6] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,15,8] = [[5,8,4,11,5,4,7,14]] ∧
    prefixPredecessors [5,8,4,11,5,4,7,14] = [[2,14,1,15,12,1,13,16]] ∧
    prefixPredecessors [2,14,1,15,12,1,13,16] = [[1,7,0,17,15,10,6,8]] ∧
    prefixPredecessors [1,7,0,17,15,10,6,8] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,15,17] = [[5,8,4,11,5,4,7,18]] ∧
    prefixPredecessors [5,8,4,11,5,4,7,18] = [[2,14,1,15,12,1,13,18]] ∧
    prefixPredecessors [2,14,1,15,12,1,13,18] = [[1,7,0,17,15,10,6,9]] ∧
    prefixPredecessors [1,7,0,17,15,10,6,9] = [] ∧
    prefixPredecessors [10,16,9,2,11,17,6,8] = [[5,8,4,11,5,8,13,3]] ∧
    prefixPredecessors [5,8,4,11,5,8,13,3] = [[2,14,1,15,12,3,16,11]] ∧
    prefixPredecessors [2,14,1,15,12,3,16,11] = [[1,7,0,17,15,11,7,15]] ∧
    prefixPredecessors [1,7,0,17,15,11,7,15] = [] ∧
    prefixPredecessors [10,16,9,2,11,17,6,17] = [[5,8,4,11,5,8,13,8]] ∧
    prefixPredecessors [5,8,4,11,5,8,13,8] = [[2,14,1,15,12,3,16,13]] ∧
    prefixPredecessors [2,14,1,15,12,3,16,13] = [[1,7,0,17,15,11,7,16]] ∧
    prefixPredecessors [1,7,0,17,15,11,7,16] = [] ∧
    prefixPredecessors [10,16,9,2,11,17,15,8] = [[5,8,4,11,5,8,17,13]] ∧
    prefixPredecessors [5,8,4,11,5,8,17,13] = [[2,14,1,15,12,3,18,16]] ∧
    prefixPredecessors [2,14,1,15,12,3,18,16] = [[1,7,0,17,15,11,8,18]] ∧
    prefixPredecessors [1,7,0,17,15,11,8,18] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_10 :
    prefixPredecessors [10,16,9,2,11,17,15,17] = [[5,8,4,11,5,8,17,18]] ∧
    prefixPredecessors [5,8,4,11,5,8,17,18] = [[2,14,1,15,12,3,18,18]] ∧
    prefixPredecessors [2,14,1,15,12,3,18,18] = [] ∧
    prefixPredecessors [11,6,16,0,1,8,2,12] = [[5,13,7,10,0,4,1,6]] ∧
    prefixPredecessors [5,13,7,10,0,4,1,6] = [[2,16,13,4,10,1,10,12]] ∧
    prefixPredecessors [2,16,13,4,10,1,10,12] = [[1,8,6,12,4,10,14,15]] ∧
    prefixPredecessors [1,8,6,12,4,10,14,15] = [[10,16,9,2,2,8,6,9],[10,16,9,2,2,8,6,18],[10,16,9,2,2,8,15,18],[10,16,9,2,2,17,6,9],[10,16,9,2,2,17,6,18],[10,16,9,2,2,17,15,18],[10,16,9,2,11,8,6,9],[10,16,9,2,11,8,6,18],[10,16,9,2,11,8,15,18],[10,16,9,2,11,17,6,9],[10,16,9,2,11,17,6,18],[10,16,9,2,11,17,15,18]] ∧
    prefixPredecessors [10,16,9,2,2,8,6,9] = [[5,8,4,11,0,14,2,9],[5,8,4,11,0,14,2,14]] ∧
    prefixPredecessors [5,8,4,11,0,14,2,9] = [[2,14,1,15,9,16,10,14]] ∧
    prefixPredecessors [2,14,1,15,9,16,10,14] = [[1,7,0,17,14,7,15,6]] ∧
    prefixPredecessors [1,7,0,17,14,7,15,6] = [] ∧
    prefixPredecessors [10,16,9,2,2,8,6,18] = [] ∧
    prefixPredecessors [10,16,9,2,2,8,15,18] = [[5,8,4,11,0,14,7,9]] ∧
    prefixPredecessors [5,8,4,11,0,14,7,9] = [[2,14,1,15,9,16,13,4],[2,14,1,15,9,16,13,9]] ∧
    prefixPredecessors [2,14,1,15,9,16,13,4] = [[1,7,0,17,14,7,16,11]] ∧
    prefixPredecessors [2,14,1,15,9,16,13,9] = [[1,7,0,17,14,7,16,14]] ∧
    prefixPredecessors [1,7,0,17,14,7,16,14] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,6,9] = [[5,8,4,11,0,18,12,14]] ∧
    prefixPredecessors [5,8,4,11,0,18,12,14] = [[2,14,1,15,9,18,15,16]] ∧
    prefixPredecessors [10,16,9,2,2,17,6,18] = [[5,8,4,11,0,18,12,18]] ∧
    prefixPredecessors [10,16,9,2,2,17,15,18] = [[5,8,4,11,0,18,17,8]] ∧
    prefixPredecessors [10,16,9,2,11,8,6,9] = [[5,8,4,11,5,4,3,4]] ∧
    prefixPredecessors [10,16,9,2,11,8,6,18] = [[5,8,4,11,5,4,3,9]] ∧
    prefixPredecessors [5,8,4,11,5,4,3,9] = [[2,14,1,15,12,1,11,14]] ∧
    prefixPredecessors [2,14,1,15,12,1,11,14] = [[1,7,0,17,15,10,5,7]] ∧
    prefixPredecessors [1,7,0,17,15,10,5,7] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,15,18] = [] ∧
    prefixPredecessors [10,16,9,2,11,17,6,9] = [[5,8,4,11,5,8,13,4],[5,8,4,11,5,8,13,9]] ∧
    prefixPredecessors [5,8,4,11,5,8,13,4] = [[2,14,1,15,12,3,16,11]] ∧
    prefixPredecessors [5,8,4,11,5,8,13,9] = [[2,14,1,15,12,3,16,14]] ∧
    prefixPredecessors [2,14,1,15,12,3,16,14] = [[1,7,0,17,15,11,7,17]] ∧
    prefixPredecessors [1,7,0,17,15,11,7,17] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_11 :
    prefixPredecessors [10,16,9,2,11,17,6,18] = [[5,8,4,11,5,8,13,8]] ∧
    prefixPredecessors [10,16,9,2,11,17,15,18] = [[5,8,4,11,5,8,17,18]] ∧
    prefixPredecessors [11,6,16,0,1,8,11,3] = [[5,13,7,10,0,4,5,11]] ∧
    prefixPredecessors [5,13,7,10,0,4,5,11] = [[2,16,13,4,10,1,12,15],[14,17,9,0,0,4,1,9],[14,17,9,0,0,13,1,9]] ∧
    prefixPredecessors [2,16,13,4,10,1,12,15] = [[1,8,6,12,4,10,15,17]] ∧
    prefixPredecessors [1,8,6,12,4,10,15,17] = [[10,16,9,2,2,8,7,9],[10,16,9,2,2,17,7,9],[10,16,9,2,11,8,7,9],[10,16,9,2,11,17,7,9]] ∧
    prefixPredecessors [10,16,9,2,2,8,7,9] = [[5,8,4,11,0,14,3,4]] ∧
    prefixPredecessors [5,8,4,11,0,14,3,4] = [[2,14,1,15,9,16,11,1]] ∧
    prefixPredecessors [2,14,1,15,9,16,11,1] = [[1,7,0,17,14,7,15,10]] ∧
    prefixPredecessors [1,7,0,17,14,7,15,10] = [] ∧
    prefixPredecessors [10,16,9,2,2,17,7,9] = [[5,8,4,11,0,18,13,4],[5,8,4,11,0,18,13,9]] ∧
    prefixPredecessors [5,8,4,11,0,18,13,4] = [[2,14,1,15,9,18,16,1]] ∧
    prefixPredecessors [2,14,1,15,9,18,16,1] = [[1,7,0,17,14,8,18,0]] ∧
    prefixPredecessors [1,7,0,17,14,8,18,0] = [] ∧
    prefixPredecessors [5,8,4,11,0,18,13,9] = [[2,14,1,15,9,18,16,4],[2,14,1,15,9,18,16,9]] ∧
    prefixPredecessors [2,14,1,15,9,18,16,4] = [[1,7,0,17,14,8,18,1]] ∧
    prefixPredecessors [1,7,0,17,14,8,18,1] = [] ∧
    prefixPredecessors [2,14,1,15,9,18,16,9] = [[1,7,0,17,14,8,18,4],[1,7,0,17,14,8,18,9]] ∧
    prefixPredecessors [1,7,0,17,14,8,18,4] = [] ∧
    prefixPredecessors [1,7,0,17,14,8,18,9] = [] ∧
    prefixPredecessors [10,16,9,2,11,8,7,9] = [[5,8,4,11,5,4,3,9],[5,8,4,11,5,4,3,14]] ∧
    prefixPredecessors [5,8,4,11,5,4,3,14] = [[2,14,1,15,12,1,11,16]] ∧
    prefixPredecessors [2,14,1,15,12,1,11,16] = [[1,7,0,17,15,10,5,8]] ∧
    prefixPredecessors [1,7,0,17,15,10,5,8] = [] ∧
    prefixPredecessors [10,16,9,2,11,17,7,9] = [[5,8,4,11,5,8,13,14]] ∧
    prefixPredecessors [5,8,4,11,5,8,13,14] = [[2,14,1,15,12,3,16,16]] ∧
    prefixPredecessors [2,14,1,15,12,3,16,16] = [[1,7,0,17,15,11,7,18]] ∧
    prefixPredecessors [1,7,0,17,15,11,7,18] = [] ∧
    prefixPredecessors [14,17,9,0,0,4,1,9] = [[7,8,14,9,9,11,10,4],[7,8,14,9,9,11,10,9]] ∧
    prefixPredecessors [7,8,14,9,9,11,10,4] = [[3,14,6,9,9,15,14,11],[3,14,6,9,14,15,4,12],[3,14,6,14,14,5,5,2]] ∧
    prefixPredecessors [3,14,6,9,9,15,14,11] = [[1,17,2,9,9,17,16,15],[1,17,2,9,14,17,6,15],[1,17,2,14,14,7,7,5]] ∧
    prefixPredecessors [1,17,2,9,9,17,16,15] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_12 :
    prefixPredecessors [1,17,2,9,14,17,6,15] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,7,5] = [] ∧
    prefixPredecessors [3,14,6,9,14,15,4,12] = [[1,17,2,9,17,7,2,6],[1,17,2,14,16,17,1,16]] ∧
    prefixPredecessors [1,17,2,9,17,7,2,6] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,1,16] = [] ∧
    prefixPredecessors [3,14,6,14,14,5,5,2] = [[1,17,2,17,6,12,12,0]] ∧
    prefixPredecessors [1,17,2,17,6,12,12,0] = [] ∧
    prefixPredecessors [7,8,14,9,9,11,10,9] = [[3,14,6,9,9,15,14,14],[3,14,6,9,14,15,4,9],[3,14,6,9,14,15,4,14],[3,14,6,14,14,5,5,4]] ∧
    prefixPredecessors [3,14,6,9,9,15,14,14] = [[1,17,2,9,9,17,16,16],[1,17,2,9,14,17,6,17],[1,17,2,14,14,7,7,7]] ∧
    prefixPredecessors [1,17,2,9,9,17,16,16] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,6,17] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,7,7] = [] ∧
    prefixPredecessors [3,14,6,9,14,15,4,9] = [[1,17,2,9,17,7,2,4],[1,17,2,14,16,17,1,9],[1,17,2,14,16,17,1,14]] ∧
    prefixPredecessors [1,17,2,9,17,7,2,4] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,1,9] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,1,14] = [] ∧
    prefixPredecessors [3,14,6,9,14,15,4,14] = [[1,17,2,9,17,7,2,7],[1,17,2,14,16,17,1,17]] ∧
    prefixPredecessors [1,17,2,9,17,7,2,7] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,1,17] = [] ∧
    prefixPredecessors [3,14,6,14,14,5,5,4] = [[1,17,2,17,6,12,12,1]] ∧
    prefixPredecessors [1,17,2,17,6,12,12,1] = [] ∧
    prefixPredecessors [14,17,9,0,0,13,1,9] = [[7,8,14,9,9,16,0,4]] ∧
    prefixPredecessors [7,8,14,9,9,16,0,4] = [[3,14,6,9,14,17,9,11],[3,14,6,14,14,7,10,1]] ∧
    prefixPredecessors [3,14,6,9,14,17,9,11] = [[1,17,2,9,17,8,4,15],[1,17,2,14,16,18,4,5],[1,17,2,14,16,18,9,5]] ∧
    prefixPredecessors [1,17,2,9,17,8,4,15] = [] ∧
    prefixPredecessors [1,17,2,14,16,18,4,5] = [] ∧
    prefixPredecessors [1,17,2,14,16,18,9,5] = [] ∧
    prefixPredecessors [3,14,6,14,14,7,10,1] = [[1,17,2,17,6,13,14,10]] ∧
    prefixPredecessors [1,17,2,17,6,13,14,10] = [] ∧
    prefixPredecessors [11,6,16,0,1,8,11,12] = [[5,13,7,10,0,4,5,16]] ∧
    prefixPredecessors [5,13,7,10,0,4,5,16] = [[2,16,13,4,10,1,12,17]] ∧
    prefixPredecessors [2,16,13,4,10,1,12,17] = [[1,8,6,12,4,10,15,18]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_13 :
    prefixPredecessors [1,8,6,12,4,10,15,18] = [] ∧
    prefixPredecessors [11,6,16,0,1,17,2,3] = [[5,13,7,10,0,8,11,1]] ∧
    prefixPredecessors [5,13,7,10,0,8,11,1] = [[2,16,13,4,10,3,15,10]] ∧
    prefixPredecessors [2,16,13,4,10,3,15,10] = [[1,8,6,12,4,11,17,4]] ∧
    prefixPredecessors [1,8,6,12,4,11,17,4] = [] ∧
    prefixPredecessors [11,6,16,0,1,17,2,12] = [[5,13,7,10,0,8,11,5]] ∧
    prefixPredecessors [5,13,7,10,0,8,11,5] = [[2,16,13,4,10,3,15,12],[14,17,9,0,0,8,3,2],[14,17,9,0,0,8,3,11],[14,17,9,0,0,8,12,2],[14,17,9,0,0,8,12,11],[14,17,9,0,0,17,3,2],[14,17,9,0,0,17,3,11],[14,17,9,0,0,17,12,2],[14,17,9,0,0,17,12,11]] ∧
    prefixPredecessors [2,16,13,4,10,3,15,12] = [[1,8,6,12,4,11,17,5]] ∧
    prefixPredecessors [1,8,6,12,4,11,17,5] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,3,2] = [[7,8,14,9,9,13,11,0]] ∧
    prefixPredecessors [7,8,14,9,9,13,11,0] = [[3,14,6,9,14,16,5,0],[3,14,6,14,14,6,5,10]] ∧
    prefixPredecessors [3,14,6,9,14,16,5,0] = [[1,17,2,9,17,7,12,9]] ∧
    prefixPredecessors [1,17,2,9,17,7,12,9] = [] ∧
    prefixPredecessors [3,14,6,14,14,6,5,10] = [[1,17,2,17,6,13,2,5]] ∧
    prefixPredecessors [1,17,2,17,6,13,2,5] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,3,11] = [[7,8,14,9,9,13,11,5]] ∧
    prefixPredecessors [7,8,14,9,9,13,11,5] = [[3,14,6,9,9,16,15,2],[3,14,6,9,14,16,5,2],[3,14,6,14,14,6,5,12]] ∧
    prefixPredecessors [3,14,6,9,9,16,15,2] = [[1,17,2,9,9,18,7,1],[1,17,2,9,14,17,17,0],[1,17,2,14,14,7,17,10]] ∧
    prefixPredecessors [1,17,2,9,9,18,7,1] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,17,0] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,17,10] = [] ∧
    prefixPredecessors [3,14,6,9,14,16,5,2] = [[1,17,2,9,17,7,12,10],[1,17,2,14,16,17,12,0]] ∧
    prefixPredecessors [1,17,2,9,17,7,12,10] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,12,0] = [] ∧
    prefixPredecessors [3,14,6,14,14,6,5,12] = [[1,17,2,17,6,13,2,6]] ∧
    prefixPredecessors [1,17,2,17,6,13,2,6] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,12,2] = [[7,8,14,9,9,13,15,10]] ∧
    prefixPredecessors [7,8,14,9,9,13,15,10] = [[3,14,6,9,9,16,17,4],[3,14,6,9,14,16,7,5],[3,14,6,14,14,6,7,15]] ∧
    prefixPredecessors [3,14,6,9,9,16,17,4] = [[1,17,2,9,9,18,8,2],[1,17,2,9,14,17,18,1],[1,17,2,14,14,7,18,11]] ∧
    prefixPredecessors [1,17,2,9,9,18,8,2] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,18,1] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,18,11] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_14 :
    prefixPredecessors [3,14,6,9,14,16,7,5] = [[1,17,2,9,17,7,13,12],[1,17,2,14,16,17,13,2]] ∧
    prefixPredecessors [1,17,2,9,17,7,13,12] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,13,2] = [] ∧
    prefixPredecessors [3,14,6,14,14,6,7,15] = [[1,17,2,17,6,13,3,7]] ∧
    prefixPredecessors [1,17,2,17,6,13,3,7] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,12,11] = [[7,8,14,9,9,13,15,15]] ∧
    prefixPredecessors [7,8,14,9,9,13,15,15] = [[3,14,6,9,9,16,17,7],[3,14,6,9,14,16,7,7],[3,14,6,14,14,6,7,17]] ∧
    prefixPredecessors [3,14,6,9,9,16,17,7] = [[1,17,2,9,9,18,8,3],[1,17,2,9,14,17,18,3],[1,17,2,14,14,7,18,13]] ∧
    prefixPredecessors [1,17,2,9,9,18,8,3] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,18,3] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,18,13] = [] ∧
    prefixPredecessors [3,14,6,9,14,16,7,7] = [[1,17,2,9,17,7,13,13],[1,17,2,14,16,17,13,3]] ∧
    prefixPredecessors [1,17,2,9,17,7,13,13] = [] ∧
    prefixPredecessors [1,17,2,14,16,17,13,3] = [] ∧
    prefixPredecessors [3,14,6,14,14,6,7,17] = [[1,17,2,17,6,13,3,8]] ∧
    prefixPredecessors [1,17,2,17,6,13,3,8] = [] ∧
    prefixPredecessors [14,17,9,0,0,17,3,2] = [[7,8,14,9,9,18,1,1]] ∧
    prefixPredecessors [7,8,14,9,9,18,1,1] = [[3,14,6,9,14,18,10,0],[3,14,6,14,14,8,10,10]] ∧
    prefixPredecessors [3,14,6,9,14,18,10,0] = [[1,17,2,14,16,18,14,9]] ∧
    prefixPredecessors [1,17,2,14,16,18,14,9] = [] ∧
    prefixPredecessors [3,14,6,14,14,8,10,10] = [[1,17,2,17,6,14,4,15]] ∧
    prefixPredecessors [1,17,2,17,6,14,4,15] = [] ∧
    prefixPredecessors [14,17,9,0,0,17,3,11] = [[7,8,14,9,9,18,1,5]] ∧
    prefixPredecessors [7,8,14,9,9,18,1,5] = [[3,14,6,9,14,18,10,2],[3,14,6,14,14,8,10,12]] ∧
    prefixPredecessors [3,14,6,9,14,18,10,2] = [[1,17,2,9,17,8,15,0],[1,17,2,14,16,18,14,10]] ∧
    prefixPredecessors [1,17,2,9,17,8,15,0] = [] ∧
    prefixPredecessors [1,17,2,14,16,18,14,10] = [] ∧
    prefixPredecessors [3,14,6,14,14,8,10,12] = [[1,17,2,17,6,14,4,16]] ∧
    prefixPredecessors [1,17,2,17,6,14,4,16] = [] ∧
    prefixPredecessors [14,17,9,0,0,17,12,2] = [[7,8,14,9,9,18,5,11]] ∧
    prefixPredecessors [7,8,14,9,9,18,5,11] = [[3,14,6,9,14,18,12,5],[3,14,6,14,14,8,12,15]] ∧
    prefixPredecessors [3,14,6,9,14,18,12,5] = [[1,17,2,9,17,8,16,2],[1,17,2,14,16,18,15,12]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_15 :
    prefixPredecessors [1,17,2,9,17,8,16,2] = [] ∧
    prefixPredecessors [1,17,2,14,16,18,15,12] = [] ∧
    prefixPredecessors [3,14,6,14,14,8,12,15] = [[1,17,2,17,6,14,5,17]] ∧
    prefixPredecessors [1,17,2,17,6,14,5,17] = [] ∧
    prefixPredecessors [14,17,9,0,0,17,12,11] = [[7,8,14,9,9,18,5,15]] ∧
    prefixPredecessors [7,8,14,9,9,18,5,15] = [[3,14,6,9,14,18,12,7],[3,14,6,14,14,8,12,17]] ∧
    prefixPredecessors [3,14,6,9,14,18,12,7] = [[1,17,2,9,17,8,16,3],[1,17,2,14,16,18,15,13]] ∧
    prefixPredecessors [1,17,2,9,17,8,16,3] = [] ∧
    prefixPredecessors [1,17,2,14,16,18,15,13] = [] ∧
    prefixPredecessors [3,14,6,14,14,8,12,17] = [[1,17,2,17,6,14,5,18]] ∧
    prefixPredecessors [1,17,2,17,6,14,5,18] = [] ∧
    prefixPredecessors [11,6,16,0,1,17,11,3] = [[5,13,7,10,0,8,15,11]] ∧
    prefixPredecessors [5,13,7,10,0,8,15,11] = [[2,16,13,4,10,3,17,15],[14,17,9,0,0,8,7,4],[14,17,9,0,0,8,7,13],[14,17,9,0,0,8,16,4],[14,17,9,0,0,8,16,13],[14,17,9,0,0,17,7,4],[14,17,9,0,0,17,7,13],[14,17,9,0,0,17,16,4],[14,17,9,0,0,17,16,13]] ∧
    prefixPredecessors [2,16,13,4,10,3,17,15] = [[1,8,6,12,4,11,18,7]] ∧
    prefixPredecessors [1,8,6,12,4,11,18,7] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,7,4] = [[7,8,14,9,9,13,13,1]] ∧
    prefixPredecessors [7,8,14,9,9,13,13,1] = [[3,14,6,9,9,16,16,0],[3,14,6,9,14,16,6,0],[3,14,6,14,14,6,6,10]] ∧
    prefixPredecessors [3,14,6,9,9,16,16,0] = [[1,17,2,9,9,18,7,10],[1,17,2,9,14,17,17,9]] ∧
    prefixPredecessors [1,17,2,9,9,18,7,10] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,17,9] = [] ∧
    prefixPredecessors [3,14,6,9,14,16,6,0] = [[1,17,2,14,16,17,12,9]] ∧
    prefixPredecessors [1,17,2,14,16,17,12,9] = [] ∧
    prefixPredecessors [3,14,6,14,14,6,6,10] = [[1,17,2,17,6,13,2,15]] ∧
    prefixPredecessors [1,17,2,17,6,13,2,15] = [] ∧
    prefixPredecessors [14,17,9,0,0,8,7,13] = [[7,8,14,9,9,13,13,6]] ∧
    prefixPredecessors [7,8,14,9,9,13,13,6] = [[3,14,6,9,9,16,16,2],[3,14,6,9,14,16,6,3],[3,14,6,14,14,6,6,13]] ∧
    prefixPredecessors [3,14,6,9,9,16,16,2] = [[1,17,2,9,9,18,7,11],[1,17,2,9,14,17,17,10],[1,17,2,14,14,7,18,0]] ∧
    prefixPredecessors [1,17,2,9,9,18,7,11] = [] ∧
    prefixPredecessors [1,17,2,9,14,17,17,10] = [] ∧
    prefixPredecessors [1,17,2,14,14,7,18,0] = [] ∧
    prefixPredecessors [3,14,6,9,14,16,6,3] = [[1,17,2,9,17,7,13,1],[1,17,2,14,16,17,12,11]] ∧
    prefixPredecessors [1,17,2,9,17,7,13,1] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows11.rows_15

end Actual196CommonHeadEighteenThirdSavedRows11
