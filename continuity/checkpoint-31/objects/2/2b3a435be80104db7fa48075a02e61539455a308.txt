import P196.Agent104P620Witness.PrefixInverse

/-!
Exact new rows from the saved third-head18 continuation. These are complete
ordered inverse equalities; no actual-orbit exclusion follows without a separate
ancestry proof. Previously saved rows are reused without inverse evaluation.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows09

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,7,2,3,1,2,3,8] = [] ∧
    prefixPredecessors [1,7,4,12,15,11,7,18] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,0,13] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,10,12] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,5,3] = [] ∧
    prefixPredecessors [1,7,3,7,18,6,5,13] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,3,9] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,0,9] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,0,14] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,10,14] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,5,4] = [] ∧
    prefixPredecessors [1,7,3,7,18,6,5,14] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,4,10] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,1,15] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,11,15] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,6,5] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,1,0] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,5,10] = [[3,10,16,0,15,15,12,4]] ∧
    prefixPredecessors [3,10,16,0,15,15,12,4] = [[1,15,7,10,7,7,16,1]] ∧
    prefixPredecessors [1,15,7,10,7,7,16,1] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,5,9] = [[3,10,16,0,15,15,12,4],[3,10,16,0,15,15,12,9]] ∧
    prefixPredecessors [3,10,16,0,15,15,12,9] = [[1,15,7,10,7,7,16,4],[1,15,7,10,7,7,16,9]] ∧
    prefixPredecessors [1,15,7,10,7,7,16,4] = [] ∧
    prefixPredecessors [1,15,7,10,7,7,16,9] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,5,14] = [[3,10,16,0,15,15,12,6]] ∧
    prefixPredecessors [3,10,16,0,15,15,12,6] = [[1,15,7,10,7,7,16,2]] ∧
    prefixPredecessors [1,15,7,10,7,7,16,2] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,15,9] = [[3,10,16,0,15,17,17,4],[3,10,16,0,15,17,17,9]] ∧
    prefixPredecessors [3,10,16,0,15,17,17,4] = [[1,15,7,10,7,8,18,11]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,11] = [] ∧
    prefixPredecessors [3,10,16,0,15,17,17,9] = [[1,15,7,10,7,8,18,14]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,14] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_01 :
    prefixPredecessors [7,1,13,2,11,16,15,14] = [[3,10,16,0,15,17,17,6]] ∧
    prefixPredecessors [3,10,16,0,15,17,17,6] = [[1,15,7,10,7,8,18,12]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,12] = [] ∧
    prefixPredecessors [7,1,13,2,16,2,1,10] = [[3,10,16,0,18,0,10,14]] ∧
    prefixPredecessors [3,10,16,0,18,0,10,14] = [[1,15,7,10,8,10,4,17]] ∧
    prefixPredecessors [1,15,7,10,8,10,4,17] = [] ∧
    prefixPredecessors [7,1,13,2,16,2,6,0] = [] ∧
    prefixPredecessors [7,1,13,2,16,2,6,4] = [[3,10,16,0,18,0,13,1]] ∧
    prefixPredecessors [3,10,16,0,18,0,13,1] = [[1,15,7,10,8,10,6,0]] ∧
    prefixPredecessors [1,15,7,10,8,10,6,0] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,11,9] = [[3,10,16,0,18,2,15,14]] ∧
    prefixPredecessors [3,10,16,0,18,2,15,14] = [[1,15,7,10,8,11,7,7]] ∧
    prefixPredecessors [1,15,7,10,8,11,7,7] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,16,4] = [[3,10,16,0,18,2,18,1]] ∧
    prefixPredecessors [3,10,16,0,18,2,18,1] = [[1,15,7,10,8,11,8,10]] ∧
    prefixPredecessors [1,15,7,10,8,11,8,10] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,16,9] = [[3,10,16,0,18,2,18,4],[3,10,16,0,18,2,18,9]] ∧
    prefixPredecessors [3,10,16,0,18,2,18,4] = [[1,15,7,10,8,11,8,12]] ∧
    prefixPredecessors [1,15,7,10,8,11,8,12] = [] ∧
    prefixPredecessors [3,10,16,0,18,2,18,9] = [[1,15,7,10,8,11,8,9],[1,15,7,10,8,11,8,14]] ∧
    prefixPredecessors [1,15,7,10,8,11,8,9] = [] ∧
    prefixPredecessors [1,15,7,10,8,11,8,14] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,15,9] = [[3,10,16,3,0,16,7,4]] ∧
    prefixPredecessors [3,10,16,3,0,16,7,4] = [[1,15,7,11,9,17,13,1]] ∧
    prefixPredecessors [1,15,7,11,9,17,13,1] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,15,14] = [[3,10,16,3,0,16,7,7]] ∧
    prefixPredecessors [3,10,16,3,0,16,7,7] = [[1,15,7,11,9,17,13,3]] ∧
    prefixPredecessors [1,15,7,11,9,17,13,3] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,1,0] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,5,10] = [[3,10,16,3,0,18,12,4]] ∧
    prefixPredecessors [3,10,16,3,0,18,12,4] = [[1,15,7,11,9,18,15,11]] ∧
    prefixPredecessors [1,15,7,11,9,18,15,11] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_02 :
    prefixPredecessors [7,1,13,7,1,17,5,9] = [[3,10,16,3,0,18,12,4],[3,10,16,3,0,18,12,9]] ∧
    prefixPredecessors [3,10,16,3,0,18,12,9] = [[1,15,7,11,9,18,15,14]] ∧
    prefixPredecessors [1,15,7,11,9,18,15,14] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,5,14] = [[3,10,16,3,0,18,12,6]] ∧
    prefixPredecessors [3,10,16,3,0,18,12,6] = [[1,15,7,11,9,18,15,12]] ∧
    prefixPredecessors [1,15,7,11,9,18,15,12] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,11,9] = [[3,10,16,3,3,1,5,9],[3,10,16,3,3,1,5,14]] ∧
    prefixPredecessors [3,10,16,3,3,1,5,9] = [[1,15,7,11,11,0,2,9],[1,15,7,11,11,0,2,14]] ∧
    prefixPredecessors [1,15,7,11,11,0,2,9] = [] ∧
    prefixPredecessors [1,15,7,11,11,0,2,14] = [] ∧
    prefixPredecessors [3,10,16,3,3,1,5,14] = [[1,15,7,11,11,0,2,17]] ∧
    prefixPredecessors [1,15,7,11,11,0,2,17] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,16,4] = [[3,10,16,3,3,1,8,2]] ∧
    prefixPredecessors [3,10,16,3,3,1,8,2] = [[1,15,7,11,11,0,4,1]] ∧
    prefixPredecessors [1,15,7,11,11,0,4,1] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,16,9] = [[3,10,16,3,3,1,8,4]] ∧
    prefixPredecessors [3,10,16,3,3,1,8,4] = [[1,15,7,11,11,0,4,2]] ∧
    prefixPredecessors [1,15,7,11,11,0,4,2] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,1,10] = [[3,10,16,3,3,3,10,14]] ∧
    prefixPredecessors [3,10,16,3,3,3,10,14] = [[1,15,7,11,11,1,5,7]] ∧
    prefixPredecessors [1,15,7,11,11,1,5,7] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,6,0] = [] ∧
    prefixPredecessors [7,1,13,7,6,7,6,4] = [[3,10,16,3,3,3,13,1]] ∧
    prefixPredecessors [3,10,16,3,3,3,13,1] = [[1,15,7,11,11,1,6,10]] ∧
    prefixPredecessors [1,15,7,11,11,1,6,10] = [] ∧
    prefixPredecessors [7,1,17,12,11,2,1,10] = [[3,10,18,5,15,10,10,4]] ∧
    prefixPredecessors [3,10,18,5,15,10,10,4] = [[1,15,8,12,17,4,15,1]] ∧
    prefixPredecessors [7,1,17,12,11,2,6,0] = [[3,10,18,5,15,10,12,9]] ∧
    prefixPredecessors [3,10,18,5,15,10,12,9] = [[1,15,8,12,17,4,16,4],[1,15,8,12,17,4,16,9]] ∧
    prefixPredecessors [1,15,8,12,17,4,16,4] = [] ∧
    prefixPredecessors [1,15,8,12,17,4,16,9] = [] ∧
    prefixPredecessors [7,1,17,12,11,2,6,4] = [[3,10,18,5,15,10,12,11]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_03 :
    prefixPredecessors [3,10,18,5,15,10,12,11] = [[1,15,8,12,17,4,16,5]] ∧
    prefixPredecessors [1,15,8,12,17,4,16,5] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,11,9] = [[3,10,18,5,15,12,15,4],[3,10,18,5,15,12,15,9]] ∧
    prefixPredecessors [3,10,18,5,15,12,15,4] = [[1,15,8,12,17,5,17,11]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,11] = [] ∧
    prefixPredecessors [3,10,18,5,15,12,15,9] = [[1,15,8,12,17,5,17,14]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,14] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,16,4] = [[3,10,18,5,15,12,17,11]] ∧
    prefixPredecessors [3,10,18,5,15,12,17,11] = [[1,15,8,12,17,5,18,15]] ∧
    prefixPredecessors [1,15,8,12,17,5,18,15] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,16,9] = [[3,10,18,5,15,12,17,14]] ∧
    prefixPredecessors [3,10,18,5,15,12,17,14] = [[1,15,8,12,17,5,18,16]] ∧
    prefixPredecessors [1,15,8,12,17,5,18,16] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,1,0] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,5,10] = [[3,10,18,5,17,15,12,4]] ∧
    prefixPredecessors [3,10,18,5,17,15,12,4] = [[1,15,8,12,18,7,6,2]] ∧
    prefixPredecessors [1,15,8,12,18,7,6,2] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,5,9] = [[3,10,18,5,17,15,12,4],[3,10,18,5,17,15,12,9]] ∧
    prefixPredecessors [3,10,18,5,17,15,12,9] = [[1,15,8,12,18,7,6,4]] ∧
    prefixPredecessors [1,15,8,12,18,7,6,4] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,5,14] = [[3,10,18,5,17,15,12,6]] ∧
    prefixPredecessors [3,10,18,5,17,15,12,6] = [[1,15,8,12,18,7,6,3]] ∧
    prefixPredecessors [1,15,8,12,18,7,6,3] = [] ∧
    prefixPredecessors [7,1,17,12,15,16,15,9] = [[3,10,18,5,17,17,17,4],[3,10,18,5,17,17,17,9]] ∧
    prefixPredecessors [3,10,18,5,17,17,17,4] = [[1,15,8,12,18,8,8,12]] ∧
    prefixPredecessors [1,15,8,12,18,8,8,12] = [] ∧
    prefixPredecessors [3,10,18,5,17,17,17,9] = [[1,15,8,12,18,8,8,9],[1,15,8,12,18,8,8,14]] ∧
    prefixPredecessors [1,15,8,12,18,8,8,9] = [] ∧
    prefixPredecessors [1,15,8,12,18,8,8,14] = [] ∧
    prefixPredecessors [7,1,17,12,15,16,15,14] = [[3,10,18,5,17,17,17,6]] ∧
    prefixPredecessors [3,10,18,5,17,17,17,6] = [[1,15,8,12,18,8,8,13]] ∧
    prefixPredecessors [1,15,8,12,18,8,8,13] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_04 :
    prefixPredecessors [7,1,17,17,1,2,11,9] = [[3,10,18,8,0,11,5,4]] ∧
    prefixPredecessors [3,10,18,8,0,11,5,4] = [] ∧
    prefixPredecessors [7,1,17,17,1,2,16,4] = [[3,10,18,8,0,11,7,12]] ∧
    prefixPredecessors [3,10,18,8,0,11,7,12] = [] ∧
    prefixPredecessors [7,1,17,17,1,2,16,9] = [[3,10,18,8,0,11,7,9],[3,10,18,8,0,11,7,14]] ∧
    prefixPredecessors [3,10,18,8,0,11,7,9] = [] ∧
    prefixPredecessors [3,10,18,8,0,11,7,14] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,1,10] = [[3,10,18,8,0,13,10,4]] ∧
    prefixPredecessors [3,10,18,8,0,13,10,4] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,6,0] = [[3,10,18,8,0,13,12,9]] ∧
    prefixPredecessors [3,10,18,8,0,13,12,9] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,6,4] = [[3,10,18,8,0,13,12,11]] ∧
    prefixPredecessors [3,10,18,8,0,13,12,11] = [] ∧
    prefixPredecessors [7,1,17,17,5,12,15,9] = [[3,10,18,8,2,16,7,4]] ∧
    prefixPredecessors [3,10,18,8,2,16,7,4] = [[1,15,8,14,0,18,3,2]] ∧
    prefixPredecessors [1,15,8,14,0,18,3,2] = [] ∧
    prefixPredecessors [7,1,17,17,5,12,15,14] = [[3,10,18,8,2,16,7,7]] ∧
    prefixPredecessors [3,10,18,8,2,16,7,7] = [[1,15,8,14,0,18,3,3]] ∧
    prefixPredecessors [1,15,8,14,0,18,3,3] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,1,0] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,5,10] = [[3,10,18,8,2,18,12,4]] ∧
    prefixPredecessors [3,10,18,8,2,18,12,4] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,5,9] = [[3,10,18,8,2,18,12,4],[3,10,18,8,2,18,12,9]] ∧
    prefixPredecessors [3,10,18,8,2,18,12,9] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,5,14] = [[3,10,18,8,2,18,12,6]] ∧
    prefixPredecessors [3,10,18,8,2,18,12,6] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,15,9] = [[3,13,1,1,10,15,17,4],[3,13,1,1,10,15,17,9]] ∧
    prefixPredecessors [3,13,1,1,10,15,17,4] = [[1,16,10,0,5,7,18,11]] ∧
    prefixPredecessors [1,16,10,0,5,7,18,11] = [] ∧
    prefixPredecessors [3,13,1,1,10,15,17,9] = [[1,16,10,0,5,7,18,14]] ∧
    prefixPredecessors [1,16,10,0,5,7,18,14] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,15,14] = [[3,13,1,1,10,15,17,6]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_05 :
    prefixPredecessors [3,13,1,1,10,15,17,6] = [[1,16,10,0,5,7,18,12]] ∧
    prefixPredecessors [1,16,10,0,5,7,18,12] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,1,0] = [[3,13,1,1,10,18,0,0]] ∧
    prefixPredecessors [3,13,1,1,10,18,0,0] = [[1,16,10,0,5,9,0,0]] ∧
    prefixPredecessors [1,16,10,0,5,9,0,0] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,5,10] = [[3,13,1,1,10,18,2,5]] ∧
    prefixPredecessors [3,13,1,1,10,18,2,5] = [[1,16,10,0,5,9,1,2]] ∧
    prefixPredecessors [1,16,10,0,5,9,1,2] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,5,9] = [[3,13,1,1,10,18,2,4]] ∧
    prefixPredecessors [3,13,1,1,10,18,2,4] = [[1,16,10,0,5,9,1,2]] ∧
    prefixPredecessors [7,6,3,3,1,17,5,14] = [[3,13,1,1,10,18,2,7]] ∧
    prefixPredecessors [3,13,1,1,10,18,2,7] = [[1,16,10,0,5,9,1,3]] ∧
    prefixPredecessors [1,16,10,0,5,9,1,3] = [] ∧
    prefixPredecessors [7,6,3,3,6,2,11,9] = [[3,13,1,1,13,0,15,14]] ∧
    prefixPredecessors [3,13,1,1,13,0,15,14] = [[1,16,10,0,6,10,7,7]] ∧
    prefixPredecessors [1,16,10,0,6,10,7,7] = [] ∧
    prefixPredecessors [7,6,3,3,6,2,16,4] = [[3,13,1,1,13,0,18,1]] ∧
    prefixPredecessors [3,13,1,1,13,0,18,1] = [[1,16,10,0,6,10,8,10]] ∧
    prefixPredecessors [1,16,10,0,6,10,8,10] = [] ∧
    prefixPredecessors [7,6,3,3,6,2,16,9] = [[3,13,1,1,13,0,18,4],[3,13,1,1,13,0,18,9]] ∧
    prefixPredecessors [3,13,1,1,13,0,18,4] = [[1,16,10,0,6,10,8,12]] ∧
    prefixPredecessors [1,16,10,0,6,10,8,12] = [] ∧
    prefixPredecessors [3,13,1,1,13,0,18,9] = [[1,16,10,0,6,10,8,9],[1,16,10,0,6,10,8,14]] ∧
    prefixPredecessors [1,16,10,0,6,10,8,9] = [] ∧
    prefixPredecessors [1,16,10,0,6,10,8,14] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,1,10] = [[3,13,1,1,13,3,0,15]] ∧
    prefixPredecessors [3,13,1,1,13,3,0,15] = [[1,16,10,0,6,11,9,17]] ∧
    prefixPredecessors [1,16,10,0,6,11,9,17] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,6,0] = [[3,13,1,1,13,3,3,0]] ∧
    prefixPredecessors [3,13,1,1,13,3,3,0] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,6,4] = [[3,13,1,1,13,3,3,2]] ∧
    prefixPredecessors [3,13,1,1,13,3,3,2] = [[1,16,10,0,6,11,11,0]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_06 :
    prefixPredecessors [1,16,10,0,6,11,11,0] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,1,0] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,5,10] = [[3,13,1,3,15,15,12,4]] ∧
    prefixPredecessors [3,13,1,3,15,15,12,4] = [[1,16,10,1,7,17,15,11]] ∧
    prefixPredecessors [1,16,10,1,7,17,15,11] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,5,9] = [[3,13,1,3,15,15,12,4],[3,13,1,3,15,15,12,9]] ∧
    prefixPredecessors [3,13,1,3,15,15,12,9] = [[1,16,10,1,7,17,15,14]] ∧
    prefixPredecessors [1,16,10,1,7,17,15,14] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,5,14] = [[3,13,1,3,15,15,12,6]] ∧
    prefixPredecessors [3,13,1,3,15,15,12,6] = [[1,16,10,1,7,17,15,12]] ∧
    prefixPredecessors [1,16,10,1,7,17,15,12] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,15,9] = [[3,13,1,3,15,17,17,4],[3,13,1,3,15,17,17,9]] ∧
    prefixPredecessors [3,13,1,3,15,17,17,4] = [[1,16,10,1,7,18,18,1]] ∧
    prefixPredecessors [1,16,10,1,7,18,18,1] = [] ∧
    prefixPredecessors [3,13,1,3,15,17,17,9] = [[1,16,10,1,7,18,18,4],[1,16,10,1,7,18,18,9]] ∧
    prefixPredecessors [1,16,10,1,7,18,18,4] = [] ∧
    prefixPredecessors [1,16,10,1,7,18,18,9] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,15,14] = [[3,13,1,3,15,17,17,6]] ∧
    prefixPredecessors [3,13,1,3,15,17,17,6] = [[1,16,10,1,7,18,18,2]] ∧
    prefixPredecessors [1,16,10,1,7,18,18,2] = [] ∧
    prefixPredecessors [7,6,3,7,16,2,1,10] = [[3,13,1,3,18,0,10,14]] ∧
    prefixPredecessors [3,13,1,3,18,0,10,14] = [[1,16,10,1,9,0,5,7]] ∧
    prefixPredecessors [1,16,10,1,9,0,5,7] = [] ∧
    prefixPredecessors [7,6,3,7,16,2,6,0] = [] ∧
    prefixPredecessors [7,6,3,7,16,2,6,4] = [[3,13,1,3,18,0,13,1]] ∧
    prefixPredecessors [3,13,1,3,18,0,13,1] = [[1,16,10,1,9,0,6,10]] ∧
    prefixPredecessors [1,16,10,1,9,0,6,10] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,11,9] = [[3,13,1,3,18,2,15,14]] ∧
    prefixPredecessors [3,13,1,3,18,2,15,14] = [[1,16,10,1,9,1,7,17]] ∧
    prefixPredecessors [1,16,10,1,9,1,7,17] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,16,4] = [[3,13,1,3,18,2,18,1]] ∧
    prefixPredecessors [3,13,1,3,18,2,18,1] = [[1,16,10,1,9,1,9,0]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_07 :
    prefixPredecessors [1,16,10,1,9,1,9,0] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,16,9] = [[3,13,1,3,18,2,18,4],[3,13,1,3,18,2,18,9]] ∧
    prefixPredecessors [3,13,1,3,18,2,18,4] = [[1,16,10,1,9,1,9,2]] ∧
    prefixPredecessors [1,16,10,1,9,1,9,2] = [] ∧
    prefixPredecessors [3,13,1,3,18,2,18,9] = [[1,16,10,1,9,1,9,4]] ∧
    prefixPredecessors [1,16,10,1,9,1,9,4] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,11,9] = [[3,13,3,6,10,10,15,4],[3,13,3,6,10,10,15,9]] ∧
    prefixPredecessors [3,13,3,6,10,10,15,4] = [[1,16,11,2,15,4,17,11]] ∧
    prefixPredecessors [1,16,11,2,15,4,17,11] = [] ∧
    prefixPredecessors [3,13,3,6,10,10,15,9] = [[1,16,11,2,15,4,17,14]] ∧
    prefixPredecessors [1,16,11,2,15,4,17,14] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,16,4] = [[3,13,3,6,10,10,17,11]] ∧
    prefixPredecessors [3,13,3,6,10,10,17,11] = [[1,16,11,2,15,4,18,15]] ∧
    prefixPredecessors [1,16,11,2,15,4,18,15] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,16,9] = [[3,13,3,6,10,10,17,14]] ∧
    prefixPredecessors [3,13,3,6,10,10,17,14] = [[1,16,11,2,15,4,18,16]] ∧
    prefixPredecessors [1,16,11,2,15,4,18,16] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,1,10] = [[3,13,3,6,10,13,0,5]] ∧
    prefixPredecessors [3,13,3,6,10,13,0,5] = [[1,16,11,2,15,6,0,2]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,2] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,6,0] = [[3,13,3,6,10,13,2,10]] ∧
    prefixPredecessors [3,13,3,6,10,13,2,10] = [[1,16,11,2,15,6,1,5]] ∧
    prefixPredecessors [1,16,11,2,15,6,1,5] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,6,4] = [[3,13,3,6,10,13,2,12]] ∧
    prefixPredecessors [3,13,3,6,10,13,2,12] = [[1,16,11,2,15,6,1,6]] ∧
    prefixPredecessors [1,16,11,2,15,6,1,6] = [] ∧
    prefixPredecessors [7,6,7,13,5,12,15,9] = [[3,13,3,6,12,15,17,4],[3,13,3,6,12,15,17,9]] ∧
    prefixPredecessors [3,13,3,6,12,15,17,4] = [[1,16,11,2,16,7,8,12]] ∧
    prefixPredecessors [1,16,11,2,16,7,8,12] = [] ∧
    prefixPredecessors [3,13,3,6,12,15,17,9] = [[1,16,11,2,16,7,8,9],[1,16,11,2,16,7,8,14]] ∧
    prefixPredecessors [1,16,11,2,16,7,8,9] = [] ∧
    prefixPredecessors [1,16,11,2,16,7,8,14] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_08 :
    prefixPredecessors [7,6,7,13,5,12,15,14] = [[3,13,3,6,12,15,17,6]] ∧
    prefixPredecessors [3,13,3,6,12,15,17,6] = [[1,16,11,2,16,7,8,13]] ∧
    prefixPredecessors [1,16,11,2,16,7,8,13] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,1,0] = [[3,13,3,6,12,18,0,0]] ∧
    prefixPredecessors [3,13,3,6,12,18,0,0] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,5,10] = [[3,13,3,6,12,18,2,5]] ∧
    prefixPredecessors [3,13,3,6,12,18,2,5] = [[1,16,11,2,16,8,11,2]] ∧
    prefixPredecessors [1,16,11,2,16,8,11,2] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,5,9] = [[3,13,3,6,12,18,2,4]] ∧
    prefixPredecessors [3,13,3,6,12,18,2,4] = [[1,16,11,2,16,8,11,1]] ∧
    prefixPredecessors [1,16,11,2,16,8,11,1] = [] ∧
    prefixPredecessors [7,6,7,13,5,17,5,14] = [[3,13,3,6,12,18,2,7]] ∧
    prefixPredecessors [3,13,3,6,12,18,2,7] = [[1,16,11,2,16,8,11,3]] ∧
    prefixPredecessors [1,16,11,2,16,8,11,3] = [] ∧
    prefixPredecessors [7,6,7,17,11,2,1,10] = [[3,13,3,8,15,10,10,4]] ∧
    prefixPredecessors [3,13,3,8,15,10,10,4] = [[1,16,11,3,17,14,14,11]] ∧
    prefixPredecessors [1,16,11,3,17,14,14,11] = [] ∧
    prefixPredecessors [7,6,7,17,11,2,6,0] = [[3,13,3,8,15,10,12,9]] ∧
    prefixPredecessors [3,13,3,8,15,10,12,9] = [[1,16,11,3,17,14,15,14]] ∧
    prefixPredecessors [1,16,11,3,17,14,15,14] = [] ∧
    prefixPredecessors [7,6,7,17,11,2,6,4] = [[3,13,3,8,15,10,12,11]] ∧
    prefixPredecessors [3,13,3,8,15,10,12,11] = [[1,16,11,3,17,14,15,15]] ∧
    prefixPredecessors [1,16,11,3,17,14,15,15] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,11,9] = [[3,13,3,8,15,12,15,4],[3,13,3,8,15,12,15,9]] ∧
    prefixPredecessors [3,13,3,8,15,12,15,4] = [[1,16,11,3,17,15,17,1]] ∧
    prefixPredecessors [1,16,11,3,17,15,17,1] = [] ∧
    prefixPredecessors [3,13,3,8,15,12,15,9] = [[1,16,11,3,17,15,17,4],[1,16,11,3,17,15,17,9]] ∧
    prefixPredecessors [1,16,11,3,17,15,17,4] = [] ∧
    prefixPredecessors [1,16,11,3,17,15,17,9] = [] ∧
    prefixPredecessors [7,6,7,17,11,6,16,4] = [[3,13,3,8,15,12,17,11]] ∧
    prefixPredecessors [3,13,3,8,15,12,17,11] = [[1,16,11,3,17,15,18,5]] ∧
    prefixPredecessors [1,16,11,3,17,15,18,5] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_09 :
    prefixPredecessors [7,6,7,17,11,6,16,9] = [[3,13,3,8,15,12,17,14]] ∧
    prefixPredecessors [3,13,3,8,15,12,17,14] = [[1,16,11,3,17,15,18,6]] ∧
    prefixPredecessors [1,16,11,3,17,15,18,6] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,1,0] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,5,10] = [[3,13,3,8,17,15,12,4]] ∧
    prefixPredecessors [3,13,3,8,17,15,12,4] = [[1,16,11,3,18,17,5,12]] ∧
    prefixPredecessors [1,16,11,3,18,17,5,12] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,5,9] = [[3,13,3,8,17,15,12,4],[3,13,3,8,17,15,12,9]] ∧
    prefixPredecessors [3,13,3,8,17,15,12,9] = [[1,16,11,3,18,17,5,9],[1,16,11,3,18,17,5,14]] ∧
    prefixPredecessors [1,16,11,3,18,17,5,9] = [] ∧
    prefixPredecessors [1,16,11,3,18,17,5,14] = [] ∧
    prefixPredecessors [7,6,7,17,15,12,5,14] = [[3,13,3,8,17,15,12,6]] ∧
    prefixPredecessors [3,13,3,8,17,15,12,6] = [[1,16,11,3,18,17,5,13]] ∧
    prefixPredecessors [1,16,11,3,18,17,5,13] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,15,9] = [[3,13,3,8,17,17,17,4],[3,13,3,8,17,17,17,9]] ∧
    prefixPredecessors [3,13,3,8,17,17,17,4] = [[1,16,11,3,18,18,8,2]] ∧
    prefixPredecessors [1,16,11,3,18,18,8,2] = [] ∧
    prefixPredecessors [3,13,3,8,17,17,17,9] = [[1,16,11,3,18,18,8,4]] ∧
    prefixPredecessors [1,16,11,3,18,18,8,4] = [] ∧
    prefixPredecessors [7,6,7,17,15,16,15,14] = [[3,13,3,8,17,17,17,6]] ∧
    prefixPredecessors [3,13,3,8,17,17,17,6] = [[1,16,11,3,18,18,8,3]] ∧
    prefixPredecessors [1,16,11,3,18,18,8,3] = [] ∧
    prefixPredecessors [1,7,3,7,18,6,6,15] = [] ∧
    prefixPredecessors [1,7,2,3,1,2,4,11] = [] ∧
    prefixPredecessors [1,7,2,3,2,7,1,17] = [] ∧
    prefixPredecessors [1,7,4,12,14,6,11,16] = [] ∧
    prefixPredecessors [1,7,4,12,16,16,6,6] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,1,2] = [[3,10,16,0,15,15,10,0]] ∧
    prefixPredecessors [3,10,16,0,15,15,10,0] = [] ∧
    prefixPredecessors [7,1,13,2,11,12,5,12] = [[3,10,16,0,15,15,12,5]] ∧
    prefixPredecessors [3,10,16,0,15,15,12,5] = [[1,15,7,10,7,7,16,2]] ∧
    prefixPredecessors [7,1,13,2,11,12,5,17] = [[3,10,16,0,15,15,12,8]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_10 :
    prefixPredecessors [3,10,16,0,15,15,12,8] = [[1,15,7,10,7,7,16,3]] ∧
    prefixPredecessors [1,15,7,10,7,7,16,3] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,11,2] = [[3,10,16,0,15,17,15,0]] ∧
    prefixPredecessors [3,10,16,0,15,17,15,0] = [[1,15,7,10,7,8,17,9]] ∧
    prefixPredecessors [1,15,7,10,7,8,17,9] = [] ∧
    prefixPredecessors [7,1,13,2,11,16,15,12] = [[3,10,16,0,15,17,17,5]] ∧
    prefixPredecessors [3,10,16,0,15,17,17,5] = [[1,15,7,10,7,8,18,12]] ∧
    prefixPredecessors [7,1,13,2,11,16,15,16] = [[3,10,16,0,15,17,17,7]] ∧
    prefixPredecessors [3,10,16,0,15,17,17,7] = [[1,15,7,10,7,8,18,13]] ∧
    prefixPredecessors [1,15,7,10,7,8,18,13] = [] ∧
    prefixPredecessors [7,1,13,2,16,2,1,12] = [[3,10,16,0,18,0,10,15]] ∧
    prefixPredecessors [3,10,16,0,18,0,10,15] = [[1,15,7,10,8,10,4,17]] ∧
    prefixPredecessors [7,1,13,2,16,2,6,2] = [[3,10,16,0,18,0,13,0]] ∧
    prefixPredecessors [3,10,16,0,18,0,13,0] = [[1,15,7,10,8,10,6,0]] ∧
    prefixPredecessors [7,1,13,2,16,2,6,7] = [[3,10,16,0,18,0,13,3]] ∧
    prefixPredecessors [3,10,16,0,18,0,13,3] = [[1,15,7,10,8,10,6,1]] ∧
    prefixPredecessors [1,15,7,10,8,10,6,1] = [] ∧
    prefixPredecessors [7,1,13,2,16,6,11,12] = [[3,10,16,0,18,2,15,15]] ∧
    prefixPredecessors [3,10,16,0,18,2,15,15] = [[1,15,7,10,8,11,7,7]] ∧
    prefixPredecessors [7,1,13,2,16,6,16,2] = [[3,10,16,0,18,2,18,0]] ∧
    prefixPredecessors [3,10,16,0,18,2,18,0] = [[1,15,7,10,8,11,8,10]] ∧
    prefixPredecessors [7,1,13,2,16,6,16,6] = [[3,10,16,0,18,2,18,2]] ∧
    prefixPredecessors [3,10,16,0,18,2,18,2] = [[1,15,7,10,8,11,8,11]] ∧
    prefixPredecessors [1,15,7,10,8,11,8,11] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,11,2] = [[3,10,16,3,0,16,5,1]] ∧
    prefixPredecessors [3,10,16,3,0,16,5,1] = [[1,15,7,11,9,17,12,0]] ∧
    prefixPredecessors [1,15,7,11,9,17,12,0] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,15,12] = [[3,10,16,3,0,16,7,6]] ∧
    prefixPredecessors [3,10,16,3,0,16,7,6] = [[1,15,7,11,9,17,13,2]] ∧
    prefixPredecessors [1,15,7,11,9,17,13,2] = [] ∧
    prefixPredecessors [7,1,13,7,1,12,15,16] = [[3,10,16,3,0,16,7,8]] ∧
    prefixPredecessors [3,10,16,3,0,16,7,8] = [[1,15,7,11,9,17,13,3]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_11 :
    prefixPredecessors [7,1,13,7,1,17,1,2] = [[3,10,16,3,0,18,10,0]] ∧
    prefixPredecessors [3,10,16,3,0,18,10,0] = [[1,15,7,11,9,18,14,9]] ∧
    prefixPredecessors [1,15,7,11,9,18,14,9] = [] ∧
    prefixPredecessors [7,1,13,7,1,17,5,12] = [[3,10,16,3,0,18,12,5]] ∧
    prefixPredecessors [3,10,16,3,0,18,12,5] = [[1,15,7,11,9,18,15,12]] ∧
    prefixPredecessors [7,1,13,7,1,17,5,17] = [[3,10,16,3,0,18,12,8]] ∧
    prefixPredecessors [3,10,16,3,0,18,12,8] = [[1,15,7,11,9,18,15,13]] ∧
    prefixPredecessors [1,15,7,11,9,18,15,13] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,11,12] = [[3,10,16,3,3,1,5,16]] ∧
    prefixPredecessors [3,10,16,3,3,1,5,16] = [[1,15,7,11,11,0,2,18]] ∧
    prefixPredecessors [1,15,7,11,11,0,2,18] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,16,2] = [[3,10,16,3,3,1,8,1]] ∧
    prefixPredecessors [3,10,16,3,3,1,8,1] = [[1,15,7,11,11,0,4,0]] ∧
    prefixPredecessors [1,15,7,11,11,0,4,0] = [] ∧
    prefixPredecessors [7,1,13,7,6,2,16,6] = [[3,10,16,3,3,1,8,3]] ∧
    prefixPredecessors [3,10,16,3,3,1,8,3] = [[1,15,7,11,11,0,4,1]] ∧
    prefixPredecessors [7,1,13,7,6,7,1,12] = [[3,10,16,3,3,3,10,15]] ∧
    prefixPredecessors [3,10,16,3,3,3,10,15] = [[1,15,7,11,11,1,5,7]] ∧
    prefixPredecessors [7,1,13,7,6,7,6,2] = [[3,10,16,3,3,3,13,0]] ∧
    prefixPredecessors [3,10,16,3,3,3,13,0] = [[1,15,7,11,11,1,6,10]] ∧
    prefixPredecessors [7,1,13,7,6,7,6,7] = [[3,10,16,3,3,3,13,3]] ∧
    prefixPredecessors [3,10,16,3,3,3,13,3] = [[1,15,7,11,11,1,6,11]] ∧
    prefixPredecessors [1,15,7,11,11,1,6,11] = [] ∧
    prefixPredecessors [7,1,17,12,11,2,1,12] = [[3,10,18,5,15,10,10,5]] ∧
    prefixPredecessors [3,10,18,5,15,10,10,5] = [[1,15,8,12,17,4,15,2]] ∧
    prefixPredecessors [1,15,8,12,17,4,15,2] = [] ∧
    prefixPredecessors [7,1,17,12,11,2,6,2] = [[3,10,18,5,15,10,12,10]] ∧
    prefixPredecessors [3,10,18,5,15,10,12,10] = [[1,15,8,12,17,4,16,4]] ∧
    prefixPredecessors [7,1,17,12,11,2,6,7] = [[3,10,18,5,15,10,12,13]] ∧
    prefixPredecessors [3,10,18,5,15,10,12,13] = [[1,15,8,12,17,4,16,6]] ∧
    prefixPredecessors [1,15,8,12,17,4,16,6] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,11,12] = [[3,10,18,5,15,12,15,5]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_12 :
    prefixPredecessors [3,10,18,5,15,12,15,5] = [[1,15,8,12,17,5,17,12]] ∧
    prefixPredecessors [1,15,8,12,17,5,17,12] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,16,2] = [[3,10,18,5,15,12,17,10]] ∧
    prefixPredecessors [3,10,18,5,15,12,17,10] = [[1,15,8,12,17,5,18,14]] ∧
    prefixPredecessors [1,15,8,12,17,5,18,14] = [] ∧
    prefixPredecessors [7,1,17,12,11,6,16,6] = [[3,10,18,5,15,12,17,12]] ∧
    prefixPredecessors [3,10,18,5,15,12,17,12] = [[1,15,8,12,17,5,18,15]] ∧
    prefixPredecessors [7,1,17,12,15,12,1,2] = [[3,10,18,5,17,15,10,0]] ∧
    prefixPredecessors [3,10,18,5,17,15,10,0] = [[1,15,8,12,18,7,5,0]] ∧
    prefixPredecessors [1,15,8,12,18,7,5,0] = [] ∧
    prefixPredecessors [7,1,17,12,15,12,5,12] = [[3,10,18,5,17,15,12,5]] ∧
    prefixPredecessors [3,10,18,5,17,15,12,5] = [[1,15,8,12,18,7,6,2]] ∧
    prefixPredecessors [7,1,17,12,15,12,5,17] = [[3,10,18,5,17,15,12,8]] ∧
    prefixPredecessors [3,10,18,5,17,15,12,8] = [[1,15,8,12,18,7,6,4]] ∧
    prefixPredecessors [7,1,17,12,15,16,11,2] = [[3,10,18,5,17,17,15,0]] ∧
    prefixPredecessors [3,10,18,5,17,17,15,0] = [[1,15,8,12,18,8,7,10]] ∧
    prefixPredecessors [1,15,8,12,18,8,7,10] = [] ∧
    prefixPredecessors [7,1,17,12,15,16,15,12] = [[3,10,18,5,17,17,17,5]] ∧
    prefixPredecessors [3,10,18,5,17,17,17,5] = [[1,15,8,12,18,8,8,12]] ∧
    prefixPredecessors [7,1,17,12,15,16,15,16] = [[3,10,18,5,17,17,17,7]] ∧
    prefixPredecessors [3,10,18,5,17,17,17,7] = [[1,15,8,12,18,8,8,13]] ∧
    prefixPredecessors [7,1,17,17,1,2,11,12] = [[3,10,18,8,0,11,5,6]] ∧
    prefixPredecessors [3,10,18,8,0,11,5,6] = [] ∧
    prefixPredecessors [7,1,17,17,1,2,16,2] = [[3,10,18,8,0,11,7,11]] ∧
    prefixPredecessors [3,10,18,8,0,11,7,11] = [] ∧
    prefixPredecessors [7,1,17,17,1,2,16,6] = [[3,10,18,8,0,11,7,13]] ∧
    prefixPredecessors [3,10,18,8,0,11,7,13] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,1,12] = [[3,10,18,8,0,13,10,5]] ∧
    prefixPredecessors [3,10,18,8,0,13,10,5] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,6,2] = [[3,10,18,8,0,13,12,10]] ∧
    prefixPredecessors [3,10,18,8,0,13,12,10] = [] ∧
    prefixPredecessors [7,1,17,17,1,7,6,7] = [[3,10,18,8,0,13,12,13]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_13 :
    prefixPredecessors [3,10,18,8,0,13,12,13] = [] ∧
    prefixPredecessors [7,1,17,17,5,12,11,2] = [[3,10,18,8,2,16,5,1]] ∧
    prefixPredecessors [3,10,18,8,2,16,5,1] = [[1,15,8,14,0,18,2,0]] ∧
    prefixPredecessors [1,15,8,14,0,18,2,0] = [] ∧
    prefixPredecessors [7,1,17,17,5,12,15,12] = [[3,10,18,8,2,16,7,6]] ∧
    prefixPredecessors [3,10,18,8,2,16,7,6] = [[1,15,8,14,0,18,3,3]] ∧
    prefixPredecessors [7,1,17,17,5,12,15,16] = [[3,10,18,8,2,16,7,8]] ∧
    prefixPredecessors [3,10,18,8,2,16,7,8] = [[1,15,8,14,0,18,3,4]] ∧
    prefixPredecessors [1,15,8,14,0,18,3,4] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,1,2] = [[3,10,18,8,2,18,10,0]] ∧
    prefixPredecessors [3,10,18,8,2,18,10,0] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,5,12] = [[3,10,18,8,2,18,12,5]] ∧
    prefixPredecessors [3,10,18,8,2,18,12,5] = [] ∧
    prefixPredecessors [7,1,17,17,5,17,5,17] = [[3,10,18,8,2,18,12,8]] ∧
    prefixPredecessors [3,10,18,8,2,18,12,8] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,11,2] = [[3,13,1,1,10,15,15,0]] ∧
    prefixPredecessors [3,13,1,1,10,15,15,0] = [[1,16,10,0,5,7,17,9]] ∧
    prefixPredecessors [1,16,10,0,5,7,17,9] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,11,6] = [[3,13,1,1,10,15,15,2]] ∧
    prefixPredecessors [3,13,1,1,10,15,15,2] = [[1,16,10,0,5,7,17,10]] ∧
    prefixPredecessors [1,16,10,0,5,7,17,10] = [] ∧
    prefixPredecessors [7,6,3,3,1,12,15,12] = [[3,13,1,1,10,15,17,5]] ∧
    prefixPredecessors [3,13,1,1,10,15,17,5] = [[1,16,10,0,5,7,18,12]] ∧
    prefixPredecessors [7,6,3,3,1,17,1,2] = [[3,13,1,1,10,18,0,1]] ∧
    prefixPredecessors [3,13,1,1,10,18,0,1] = [[1,16,10,0,5,9,0,0]] ∧
    prefixPredecessors [7,6,3,3,1,17,1,7] = [[3,13,1,1,10,18,0,3]] ∧
    prefixPredecessors [3,13,1,1,10,18,0,3] = [[1,16,10,0,5,9,0,1]] ∧
    prefixPredecessors [1,16,10,0,5,9,0,1] = [] ∧
    prefixPredecessors [7,6,3,3,1,17,5,12] = [[3,13,1,1,10,18,2,6]] ∧
    prefixPredecessors [3,13,1,1,10,18,2,6] = [[1,16,10,0,5,9,1,3]] ∧
    prefixPredecessors [7,6,3,3,6,2,11,12] = [[3,13,1,1,13,0,15,15]] ∧
    prefixPredecessors [3,13,1,1,13,0,15,15] = [[1,16,10,0,6,10,7,7]] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_14 :
    prefixPredecessors [7,6,3,3,6,2,11,16] = [[3,13,1,1,13,0,15,17]] ∧
    prefixPredecessors [3,13,1,1,13,0,15,17] = [[1,16,10,0,6,10,7,8]] ∧
    prefixPredecessors [1,16,10,0,6,10,7,8] = [] ∧
    prefixPredecessors [7,6,3,3,6,2,16,2] = [[3,13,1,1,13,0,18,0]] ∧
    prefixPredecessors [3,13,1,1,13,0,18,0] = [[1,16,10,0,6,10,8,10]] ∧
    prefixPredecessors [7,6,3,3,6,7,1,12] = [[3,13,1,1,13,3,0,16]] ∧
    prefixPredecessors [3,13,1,1,13,3,0,16] = [[1,16,10,0,6,11,9,17]] ∧
    prefixPredecessors [7,6,3,3,6,7,1,17] = [[3,13,1,1,13,3,0,18]] ∧
    prefixPredecessors [3,13,1,1,13,3,0,18] = [[1,16,10,0,6,11,9,18]] ∧
    prefixPredecessors [1,16,10,0,6,11,9,18] = [] ∧
    prefixPredecessors [7,6,3,3,6,7,6,2] = [[3,13,1,1,13,3,3,1]] ∧
    prefixPredecessors [3,13,1,1,13,3,3,1] = [[1,16,10,0,6,11,11,0]] ∧
    prefixPredecessors [7,6,3,7,11,12,1,2] = [[3,13,1,3,15,15,10,0]] ∧
    prefixPredecessors [3,13,1,3,15,15,10,0] = [[1,16,10,1,7,17,14,9]] ∧
    prefixPredecessors [1,16,10,1,7,17,14,9] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,1,7] = [[3,13,1,3,15,15,10,3]] ∧
    prefixPredecessors [3,13,1,3,15,15,10,3] = [[1,16,10,1,7,17,14,11]] ∧
    prefixPredecessors [1,16,10,1,7,17,14,11] = [] ∧
    prefixPredecessors [7,6,3,7,11,12,5,12] = [[3,13,1,3,15,15,12,5]] ∧
    prefixPredecessors [3,13,1,3,15,15,12,5] = [[1,16,10,1,7,17,15,12]] ∧
    prefixPredecessors [7,6,3,7,11,16,11,2] = [[3,13,1,3,15,17,15,0]] ∧
    prefixPredecessors [3,13,1,3,15,17,15,0] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,11,6] = [[3,13,1,3,15,17,15,2]] ∧
    prefixPredecessors [3,13,1,3,15,17,15,2] = [[1,16,10,1,7,18,17,0]] ∧
    prefixPredecessors [1,16,10,1,7,18,17,0] = [] ∧
    prefixPredecessors [7,6,3,7,11,16,15,12] = [[3,13,1,3,15,17,17,5]] ∧
    prefixPredecessors [3,13,1,3,15,17,17,5] = [[1,16,10,1,7,18,18,2]] ∧
    prefixPredecessors [7,6,3,7,16,2,1,12] = [[3,13,1,3,18,0,10,15]] ∧
    prefixPredecessors [3,13,1,3,18,0,10,15] = [[1,16,10,1,9,0,5,7]] ∧
    prefixPredecessors [7,6,3,7,16,2,1,17] = [[3,13,1,3,18,0,10,18]] ∧
    prefixPredecessors [3,13,1,3,18,0,10,18] = [[1,16,10,1,9,0,5,9]] ∧
    prefixPredecessors [1,16,10,1,9,0,5,9] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

theorem rows_15 :
    prefixPredecessors [7,6,3,7,16,2,6,2] = [[3,13,1,3,18,0,13,0]] ∧
    prefixPredecessors [3,13,1,3,18,0,13,0] = [[1,16,10,1,9,0,6,10]] ∧
    prefixPredecessors [7,6,3,7,16,6,11,12] = [[3,13,1,3,18,2,15,15]] ∧
    prefixPredecessors [3,13,1,3,18,2,15,15] = [[1,16,10,1,9,1,7,17]] ∧
    prefixPredecessors [7,6,3,7,16,6,11,16] = [[3,13,1,3,18,2,15,17]] ∧
    prefixPredecessors [3,13,1,3,18,2,15,17] = [[1,16,10,1,9,1,7,18]] ∧
    prefixPredecessors [1,16,10,1,9,1,7,18] = [] ∧
    prefixPredecessors [7,6,3,7,16,6,16,2] = [[3,13,1,3,18,2,18,0]] ∧
    prefixPredecessors [3,13,1,3,18,2,18,0] = [[1,16,10,1,9,1,9,0]] ∧
    prefixPredecessors [7,6,7,13,1,2,11,12] = [[3,13,3,6,10,10,15,5]] ∧
    prefixPredecessors [3,13,3,6,10,10,15,5] = [[1,16,11,2,15,4,17,12]] ∧
    prefixPredecessors [1,16,11,2,15,4,17,12] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,11,16] = [[3,13,3,6,10,10,15,7]] ∧
    prefixPredecessors [3,13,3,6,10,10,15,7] = [[1,16,11,2,15,4,17,13]] ∧
    prefixPredecessors [1,16,11,2,15,4,17,13] = [] ∧
    prefixPredecessors [7,6,7,13,1,2,16,2] = [[3,13,3,6,10,10,17,10]] ∧
    prefixPredecessors [3,13,3,6,10,10,17,10] = [[1,16,11,2,15,4,18,14]] ∧
    prefixPredecessors [1,16,11,2,15,4,18,14] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,1,12] = [[3,13,3,6,10,13,0,6]] ∧
    prefixPredecessors [3,13,3,6,10,13,0,6] = [[1,16,11,2,15,6,0,3]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,3] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,1,17] = [[3,13,3,6,10,13,0,8]] ∧
    prefixPredecessors [3,13,3,6,10,13,0,8] = [[1,16,11,2,15,6,0,4]] ∧
    prefixPredecessors [1,16,11,2,15,6,0,4] = [] ∧
    prefixPredecessors [7,6,7,13,1,7,6,2] = [[3,13,3,6,10,13,2,11]] ∧
    prefixPredecessors [3,13,3,6,10,13,2,11] = [[1,16,11,2,15,6,1,5]] ∧
    prefixPredecessors [7,6,7,13,5,12,11,2] = [[3,13,3,6,12,15,15,0]] ∧
    prefixPredecessors [3,13,3,6,12,15,15,0] = [[1,16,11,2,16,7,7,10]] ∧
    prefixPredecessors [1,16,11,2,16,7,7,10] = [] ∧
    prefixPredecessors [7,6,7,13,5,12,11,6] = [[3,13,3,6,12,15,15,2]] ∧
    prefixPredecessors [3,13,3,6,12,15,15,2] = [[1,16,11,2,16,7,7,11]] ∧
    prefixPredecessors [1,16,11,2,16,7,7,11] = [] := by
  exact ⟨(by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows09.rows_15

end Actual196CommonHeadEighteenThirdSavedRows09
