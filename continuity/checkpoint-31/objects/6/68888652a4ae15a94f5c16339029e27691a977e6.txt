import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows00

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [10,2,12,3,3,7,1,7] = [[5,1,6,1,11,13,0,3]] ∧
    prefixPredecessors [10,2,12,3,3,7,1,16] = [[5,1,6,1,11,13,0,8]] ∧
    prefixPredecessors [10,2,12,3,3,7,10,7] = [[5,1,6,1,11,13,4,13]] ∧
    prefixPredecessors [10,2,12,3,3,7,10,16] = [[5,1,6,1,11,13,4,18]] ∧
    prefixPredecessors [10,2,12,3,3,16,1,7] = [[5,1,6,1,11,17,10,3]] ∧
    prefixPredecessors [10,2,12,3,3,16,1,16] = [[5,1,6,1,11,17,10,7]] ∧
    prefixPredecessors [10,2,12,3,3,16,10,7] = [[5,1,6,1,11,17,14,13]] ∧
    prefixPredecessors [10,2,12,3,3,16,10,16] = [[5,1,6,1,11,17,14,17]] ∧
    prefixPredecessors [10,2,12,3,12,7,1,7] = [[5,1,6,1,16,3,0,13]] ∧
    prefixPredecessors [10,2,12,3,12,7,1,16] = [[5,1,6,1,16,3,0,18]] ∧
    prefixPredecessors [10,2,12,3,12,7,10,7] = [[5,1,6,1,16,3,5,3]] ∧
    prefixPredecessors [10,2,12,3,12,7,10,16] = [[5,1,6,1,16,3,5,8]] ∧
    prefixPredecessors [10,2,12,3,12,16,1,7] = [[5,1,6,1,16,7,10,13]] ∧
    prefixPredecessors [10,2,12,3,12,16,1,16] = [[5,1,6,1,16,7,10,17]] ∧
    prefixPredecessors [10,2,12,3,12,16,10,7] = [[5,1,6,1,16,7,15,3]] ∧
    prefixPredecessors [10,2,12,3,12,16,10,16] = [[5,1,6,1,16,7,15,7]] ∧
    prefixPredecessors [10,2,12,12,3,7,1,7] = [[5,1,6,6,1,13,10,3]] ∧
    prefixPredecessors [10,2,12,12,3,7,1,16] = [[5,1,6,6,1,13,10,7]] ∧
    prefixPredecessors [10,2,12,12,3,7,10,7] = [[5,1,6,6,1,13,14,13],[9,12,18,3,0,7,3,4],[9,12,18,3,0,7,3,13],[9,12,18,3,0,7,12,4],[9,12,18,3,0,7,12,13],[9,12,18,3,0,16,3,4],[9,12,18,3,0,16,3,13],[9,12,18,3,0,16,12,4],[9,12,18,3,0,16,12,13],[9,12,18,12,0,7,3,4],[9,12,18,12,0,7,3,13],[9,12,18,12,0,7,12,4],[9,12,18,12,0,7,12,13],[9,12,18,12,0,16,3,4],[9,12,18,12,0,16,3,13],[9,12,18,12,0,16,12,4],[9,12,18,12,0,16,12,13],[9,12,18,12,9,16,3,4],[9,12,18,12,9,16,3,13],[9,12,18,12,9,16,12,4],[9,12,18,12,9,16,12,13]] ∧
    prefixPredecessors [10,2,12,12,3,7,10,16] = [[5,1,6,6,1,13,14,17]] ∧
    prefixPredecessors [10,2,12,12,3,16,1,7] = [[5,1,6,6,1,18,0,3]] ∧
    prefixPredecessors [10,2,12,12,3,16,1,16] = [[5,1,6,6,1,18,0,8]] ∧
    prefixPredecessors [10,2,12,12,3,16,10,7] = [[5,1,6,6,1,18,4,13]] ∧
    prefixPredecessors [10,2,12,12,3,16,10,16] = [[5,1,6,6,1,18,4,18]] ∧
    prefixPredecessors [10,2,12,12,12,7,1,7] = [[5,1,6,6,6,3,10,13]] ∧
    prefixPredecessors [10,2,12,12,12,7,1,16] = [[5,1,6,6,6,3,10,17]] ∧
    prefixPredecessors [10,2,12,12,12,7,10,7] = [[5,1,6,6,6,3,15,3]] ∧
    prefixPredecessors [10,2,12,12,12,7,10,16] = [[5,1,6,6,6,3,15,7]] ∧
    prefixPredecessors [10,2,12,12,12,16,1,7] = [[5,1,6,6,6,8,0,13]] ∧
    prefixPredecessors [10,2,12,12,12,16,1,16] = [[5,1,6,6,6,8,0,18]] ∧
    prefixPredecessors [10,2,12,12,12,16,10,7] = [[5,1,6,6,6,8,5,3],[9,12,18,3,9,7,3,4],[9,12,18,3,9,7,3,13],[9,12,18,3,9,7,12,4],[9,12,18,3,9,7,12,13],[9,12,18,3,18,7,3,4],[9,12,18,3,18,7,3,13],[9,12,18,3,18,7,12,4],[9,12,18,3,18,7,12,13],[9,12,18,3,18,16,3,4],[9,12,18,3,18,16,3,13],[9,12,18,3,18,16,12,4],[9,12,18,3,18,16,12,13],[9,12,18,12,18,7,3,4],[9,12,18,12,18,7,3,13],[9,12,18,12,18,7,12,4],[9,12,18,12,18,7,12,13],[9,12,18,12,18,16,3,4],[9,12,18,12,18,16,3,13],[9,12,18,12,18,16,12,4],[9,12,18,12,18,16,12,13]] ∧
    prefixPredecessors [10,2,12,12,12,16,10,16] = [[5,1,6,6,6,8,5,8]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_01 :
    prefixPredecessors [10,11,3,3,3,7,1,7] = [[5,5,11,11,1,3,10,13]] ∧
    prefixPredecessors [10,11,3,3,3,7,1,16] = [[5,5,11,11,1,3,10,17]] ∧
    prefixPredecessors [10,11,3,3,3,7,10,7] = [[5,5,11,11,1,3,15,3]] ∧
    prefixPredecessors [10,11,3,3,3,7,10,16] = [[5,5,11,11,1,3,15,7]] ∧
    prefixPredecessors [10,11,3,3,3,16,1,7] = [[5,5,11,11,1,8,0,13]] ∧
    prefixPredecessors [10,11,3,3,3,16,1,16] = [[5,5,11,11,1,8,0,18]] ∧
    prefixPredecessors [10,11,3,3,3,16,10,7] = [[5,5,11,11,1,8,5,3]] ∧
    prefixPredecessors [10,11,3,3,3,16,10,16] = [[5,5,11,11,1,8,5,8]] ∧
    prefixPredecessors [10,11,3,3,12,7,1,7] = [[5,5,11,11,5,13,10,3]] ∧
    prefixPredecessors [10,11,3,3,12,7,1,16] = [[5,5,11,11,5,13,10,7]] ∧
    prefixPredecessors [10,11,3,3,12,7,10,7] = [[5,5,11,11,5,13,14,13]] ∧
    prefixPredecessors [10,11,3,3,12,7,10,16] = [[5,5,11,11,5,13,14,17]] ∧
    prefixPredecessors [10,11,3,3,12,16,1,7] = [[5,5,11,11,5,18,0,3]] ∧
    prefixPredecessors [10,11,3,3,12,16,1,16] = [[5,5,11,11,5,18,0,8]] ∧
    prefixPredecessors [10,11,3,3,12,16,10,7] = [[5,5,11,11,5,18,4,13]] ∧
    prefixPredecessors [10,11,3,3,12,16,10,16] = [[5,5,11,11,5,18,4,18]] ∧
    prefixPredecessors [10,11,3,12,3,7,1,7] = [[5,5,11,15,11,3,0,13]] ∧
    prefixPredecessors [10,11,3,12,3,7,1,16] = [[5,5,11,15,11,3,0,18]] ∧
    prefixPredecessors [10,11,3,12,3,7,10,7] = [[5,5,11,15,11,3,5,3]] ∧
    prefixPredecessors [10,11,3,12,3,7,10,16] = [[5,5,11,15,11,3,5,8]] ∧
    prefixPredecessors [10,11,3,12,3,16,1,7] = [[5,5,11,15,11,7,10,13]] ∧
    prefixPredecessors [10,11,3,12,3,16,1,16] = [[5,5,11,15,11,7,10,17]] ∧
    prefixPredecessors [10,11,3,12,3,16,10,7] = [[5,5,11,15,11,7,15,3]] ∧
    prefixPredecessors [10,11,3,12,3,16,10,16] = [[5,5,11,15,11,7,15,7]] ∧
    prefixPredecessors [10,11,3,12,12,7,1,7] = [[5,5,11,15,15,13,0,3]] ∧
    prefixPredecessors [10,11,3,12,12,7,1,16] = [[5,5,11,15,15,13,0,8]] ∧
    prefixPredecessors [10,11,3,12,12,7,10,7] = [[5,5,11,15,15,13,4,13]] ∧
    prefixPredecessors [10,11,3,12,12,7,10,16] = [[5,5,11,15,15,13,4,18]] ∧
    prefixPredecessors [10,11,3,12,12,16,1,7] = [[5,5,11,15,15,17,10,3]] ∧
    prefixPredecessors [10,11,3,12,12,16,1,16] = [[5,5,11,15,15,17,10,7]] ∧
    prefixPredecessors [10,11,3,12,12,16,10,7] = [[5,5,11,15,15,17,14,13]] ∧
    prefixPredecessors [10,11,3,12,12,16,10,16] = [[5,5,11,15,15,17,14,17]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_02 :
    prefixPredecessors [10,11,12,3,3,7,1,7] = [[5,5,16,1,1,13,10,3]] ∧
    prefixPredecessors [10,11,12,3,3,7,1,16] = [[5,5,16,1,1,13,10,7]] ∧
    prefixPredecessors [10,11,12,3,3,7,10,7] = [[5,5,16,1,1,13,14,13]] ∧
    prefixPredecessors [10,11,12,3,3,7,10,16] = [[5,5,16,1,1,13,14,17]] ∧
    prefixPredecessors [10,11,12,3,3,16,1,7] = [[5,5,16,1,1,18,0,3]] ∧
    prefixPredecessors [10,11,12,3,3,16,1,16] = [[5,5,16,1,1,18,0,8]] ∧
    prefixPredecessors [10,11,12,3,3,16,10,7] = [[5,5,16,1,1,18,4,13]] ∧
    prefixPredecessors [10,11,12,3,3,16,10,16] = [[5,5,16,1,1,18,4,18]] ∧
    prefixPredecessors [10,11,12,3,12,7,1,7] = [[5,5,16,1,6,3,10,13]] ∧
    prefixPredecessors [10,11,12,3,12,7,1,16] = [[5,5,16,1,6,3,10,17]] ∧
    prefixPredecessors [10,11,12,3,12,7,10,7] = [[5,5,16,1,6,3,15,3]] ∧
    prefixPredecessors [10,11,12,3,12,7,10,16] = [[5,5,16,1,6,3,15,7]] ∧
    prefixPredecessors [10,11,12,3,12,16,1,7] = [[5,5,16,1,6,8,0,13]] ∧
    prefixPredecessors [10,11,12,3,12,16,1,16] = [[5,5,16,1,6,8,0,18]] ∧
    prefixPredecessors [10,11,12,3,12,16,10,7] = [[5,5,16,1,6,8,5,3]] ∧
    prefixPredecessors [10,11,12,3,12,16,10,16] = [[5,5,16,1,6,8,5,8]] ∧
    prefixPredecessors [10,11,12,12,3,7,1,7] = [[5,5,16,5,11,13,0,3]] ∧
    prefixPredecessors [10,11,12,12,3,7,1,16] = [[5,5,16,5,11,13,0,8]] ∧
    prefixPredecessors [10,11,12,12,3,7,10,7] = [[5,5,16,5,11,13,4,13]] ∧
    prefixPredecessors [10,11,12,12,3,7,10,16] = [[5,5,16,5,11,13,4,18]] ∧
    prefixPredecessors [10,11,12,12,3,16,1,7] = [[5,5,16,5,11,17,10,3]] ∧
    prefixPredecessors [10,11,12,12,3,16,1,16] = [[5,5,16,5,11,17,10,7]] ∧
    prefixPredecessors [10,11,12,12,3,16,10,7] = [[5,5,16,5,11,17,14,13]] ∧
    prefixPredecessors [10,11,12,12,3,16,10,16] = [[5,5,16,5,11,17,14,17]] ∧
    prefixPredecessors [10,11,12,12,12,7,1,7] = [[5,5,16,5,16,3,0,13]] ∧
    prefixPredecessors [10,11,12,12,12,7,1,16] = [[5,5,16,5,16,3,0,18]] ∧
    prefixPredecessors [10,11,12,12,12,7,10,7] = [[5,5,16,5,16,3,5,3]] ∧
    prefixPredecessors [10,11,12,12,12,7,10,16] = [[5,5,16,5,16,3,5,8]] ∧
    prefixPredecessors [10,11,12,12,12,16,1,7] = [[5,5,16,5,16,7,10,13]] ∧
    prefixPredecessors [10,11,12,12,12,16,1,16] = [[5,5,16,5,16,7,10,17]] ∧
    prefixPredecessors [10,11,12,12,12,16,10,7] = [[5,5,16,5,16,7,15,3]] ∧
    prefixPredecessors [10,11,12,12,12,16,10,16] = [[5,5,16,5,16,7,15,7]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_03 :
    prefixPredecessors [5,1,6,1,11,13,0,3] = [[2,10,12,10,5,6,10,1]] ∧
    prefixPredecessors [2,10,12,10,5,6,10,1] = [[1,5,6,5,2,13,4,10]] ∧
    prefixPredecessors [1,5,6,5,2,13,4,10] = [[10,4,2,12,9,3,1,9],[10,4,2,12,9,3,1,18],[10,4,2,12,9,3,10,18],[10,4,11,12,9,3,1,9],[10,4,11,12,9,3,1,18],[10,4,11,12,9,3,10,18],[10,13,2,12,9,3,1,9],[10,13,2,12,9,3,1,18],[10,13,2,12,9,3,10,18],[10,13,11,12,9,3,1,9],[10,13,11,12,9,3,1,18],[10,13,11,12,9,3,10,18]] ∧
    prefixPredecessors [10,4,2,12,9,3,1,9] = [[5,2,1,6,4,11,10,4],[5,2,1,6,4,11,10,9]] ∧
    prefixPredecessors [5,2,1,6,4,11,10,4] = [[2,11,0,3,2,5,15,1]] ∧
    prefixPredecessors [2,11,0,3,2,5,15,1] = [[1,5,10,1,1,2,17,10]] ∧
    prefixPredecessors [1,5,10,1,1,2,17,10] = [] ∧
    prefixPredecessors [5,2,1,6,4,11,10,9] = [[2,11,0,3,2,5,15,4],[2,11,0,3,2,5,15,9]] ∧
    prefixPredecessors [2,11,0,3,2,5,15,4] = [[1,5,10,1,1,2,17,11]] ∧
    prefixPredecessors [1,5,10,1,1,2,17,11] = [] ∧
    prefixPredecessors [2,11,0,3,2,5,15,9] = [[1,5,10,1,1,2,17,14]] ∧
    prefixPredecessors [1,5,10,1,1,2,17,14] = [] ∧
    prefixPredecessors [10,4,2,12,9,3,1,18] = [[5,2,1,6,4,11,10,8]] ∧
    prefixPredecessors [5,2,1,6,4,11,10,8] = [[2,11,0,3,2,5,15,3]] ∧
    prefixPredecessors [2,11,0,3,2,5,15,3] = [[1,5,10,1,1,2,17,11]] ∧
    prefixPredecessors [10,4,2,12,9,3,10,18] = [[5,2,1,6,4,11,14,18]] ∧
    prefixPredecessors [5,2,1,6,4,11,14,18] = [[2,11,0,3,2,5,17,8]] ∧
    prefixPredecessors [2,11,0,3,2,5,17,8] = [[1,5,10,1,1,2,18,13]] ∧
    prefixPredecessors [1,5,10,1,1,2,18,13] = [] ∧
    prefixPredecessors [10,4,11,12,9,3,1,9] = [[5,2,5,16,4,1,10,14],[5,2,5,16,9,1,0,9],[5,2,5,16,9,1,0,14],[9,14,6,6,3,0,1,8],[9,14,6,6,3,0,1,17],[9,14,6,6,3,0,10,8],[9,14,6,6,3,0,10,17],[9,14,6,6,12,0,1,8],[9,14,6,6,12,0,1,17],[9,14,6,6,12,0,10,8],[9,14,6,6,12,0,10,17],[9,14,6,6,12,9,10,8],[9,14,6,6,12,9,10,17],[9,14,6,15,3,0,1,8],[9,14,6,15,3,0,1,17],[9,14,6,15,3,0,10,8],[9,14,6,15,3,0,10,17],[9,14,6,15,12,0,1,8],[9,14,6,15,12,0,1,17],[9,14,6,15,12,0,10,8],[9,14,6,15,12,0,10,17],[9,14,6,15,12,9,10,8],[9,14,6,15,12,9,10,17],[9,14,15,6,3,0,1,8],[9,14,15,6,3,0,1,17],[9,14,15,6,3,0,10,8],[9,14,15,6,3,0,10,17],[9,14,15,6,12,0,1,8],[9,14,15,6,12,0,1,17],[9,14,15,6,12,0,10,8],[9,14,15,6,12,0,10,17],[9,14,15,6,12,9,10,8],[9,14,15,6,12,9,10,17],[9,14,15,15,3,0,1,8],[9,14,15,15,3,0,1,17],[9,14,15,15,3,0,10,8],[9,14,15,15,3,0,10,17],[9,14,15,15,12,0,1,8],[9,14,15,15,12,0,1,17],[9,14,15,15,12,0,10,8],[9,14,15,15,12,0,10,17],[9,14,15,15,12,9,10,8],[9,14,15,15,12,9,10,17]] ∧
    prefixPredecessors [5,2,5,16,4,1,10,14] = [[2,11,2,8,2,0,15,6]] ∧
    prefixPredecessors [2,11,2,8,2,0,15,6] = [] ∧
    prefixPredecessors [5,2,5,16,9,1,0,9] = [[2,11,2,8,4,10,9,14]] ∧
    prefixPredecessors [2,11,2,8,4,10,9,14] = [[1,5,11,3,12,4,9,17],[1,5,11,3,12,4,14,16]] ∧
    prefixPredecessors [1,5,11,3,12,4,9,17] = [] ∧
    prefixPredecessors [1,5,11,3,12,4,14,16] = [] ∧
    prefixPredecessors [5,2,5,16,9,1,0,14] = [[2,11,2,8,4,10,9,16]] ∧
    prefixPredecessors [2,11,2,8,4,10,9,16] = [[1,5,11,3,12,4,9,18],[1,5,11,3,12,4,14,17]] ∧
    prefixPredecessors [1,5,11,3,12,4,9,18] = [] ∧
    prefixPredecessors [1,5,11,3,12,4,14,17] = [] ∧
    prefixPredecessors [9,14,6,6,3,0,1,8] = [[4,17,2,13,1,0,0,14]] ∧
    prefixPredecessors [4,17,2,13,1,0,0,14] = [] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_04 :
    prefixPredecessors [9,14,6,6,3,0,1,17] = [[4,17,2,13,1,0,0,18]] ∧
    prefixPredecessors [4,17,2,13,1,0,0,18] = [] ∧
    prefixPredecessors [9,14,6,6,3,0,10,8] = [[4,17,2,13,1,0,5,4]] ∧
    prefixPredecessors [4,17,2,13,1,0,5,4] = [[2,8,11,6,0,10,2,2]] ∧
    prefixPredecessors [2,8,11,6,0,10,2,2] = [[11,6,5,10,9,0,2,0],[11,6,5,10,9,0,11,0],[11,6,5,10,9,0,11,9],[11,6,14,10,9,0,2,0],[11,6,14,10,9,0,11,0],[11,6,14,10,9,0,11,9],[11,15,5,10,9,0,2,0],[11,15,5,10,9,0,11,0],[11,15,5,10,9,0,11,9],[11,15,14,10,9,0,2,0],[11,15,14,10,9,0,11,0],[11,15,14,10,9,0,11,9]] ∧
    prefixPredecessors [11,6,5,10,9,0,2,0] = [[5,13,2,5,4,10,0,10]] ∧
    prefixPredecessors [5,13,2,5,4,10,0,10] = [] ∧
    prefixPredecessors [11,6,5,10,9,0,11,0] = [[5,13,2,5,4,10,5,0]] ∧
    prefixPredecessors [5,13,2,5,4,10,5,0] = [[2,16,10,12,1,15,2,0]] ∧
    prefixPredecessors [2,16,10,12,1,15,2,0] = [[1,8,5,6,0,17,10,9]] ∧
    prefixPredecessors [1,8,5,6,0,17,10,9] = [] ∧
    prefixPredecessors [11,6,5,10,9,0,11,9] = [[5,13,2,5,4,10,5,4]] ∧
    prefixPredecessors [5,13,2,5,4,10,5,4] = [[2,16,10,12,1,15,2,2]] ∧
    prefixPredecessors [2,16,10,12,1,15,2,2] = [[1,8,5,6,0,17,10,10]] ∧
    prefixPredecessors [1,8,5,6,0,17,10,10] = [] ∧
    prefixPredecessors [11,6,14,10,9,0,2,0] = [[5,13,6,15,4,0,1,0]] ∧
    prefixPredecessors [5,13,6,15,4,0,1,0] = [[2,16,12,17,1,10,0,0]] ∧
    prefixPredecessors [2,16,12,17,1,10,0,0] = [[1,8,6,8,10,14,9,9]] ∧
    prefixPredecessors [1,8,6,8,10,14,9,9] = [] ∧
    prefixPredecessors [11,6,14,10,9,0,11,0] = [[5,13,6,15,4,0,5,10]] ∧
    prefixPredecessors [5,13,6,15,4,0,5,10] = [[2,16,12,17,1,10,2,5]] ∧
    prefixPredecessors [2,16,12,17,1,10,2,5] = [[1,8,6,8,10,14,10,12]] ∧
    prefixPredecessors [1,8,6,8,10,14,10,12] = [] ∧
    prefixPredecessors [11,6,14,10,9,0,11,9] = [[5,13,6,15,4,0,5,9],[5,13,6,15,4,0,5,14]] ∧
    prefixPredecessors [5,13,6,15,4,0,5,9] = [[2,16,12,17,1,10,2,4]] ∧
    prefixPredecessors [2,16,12,17,1,10,2,4] = [[1,8,6,8,10,14,10,11]] ∧
    prefixPredecessors [1,8,6,8,10,14,10,11] = [] ∧
    prefixPredecessors [5,13,6,15,4,0,5,14] = [[2,16,12,17,1,10,2,7]] ∧
    prefixPredecessors [2,16,12,17,1,10,2,7] = [[1,8,6,8,10,14,10,13]] ∧
    prefixPredecessors [1,8,6,8,10,14,10,13] = [] ∧
    prefixPredecessors [11,15,5,10,9,0,2,0] = [[5,17,12,4,9,10,0,10],[5,17,12,4,14,9,10,9]] ∧
    prefixPredecessors [5,17,12,4,9,10,0,10] = [[2,18,15,11,14,4,10,4]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_05 :
    prefixPredecessors [2,18,15,11,14,4,10,4] = [[1,9,7,15,16,11,14,11]] ∧
    prefixPredecessors [1,9,7,15,16,11,14,11] = [] ∧
    prefixPredecessors [5,17,12,4,14,9,10,9] = [[2,18,15,11,16,14,4,9],[2,18,15,11,16,14,4,14]] ∧
    prefixPredecessors [2,18,15,11,16,14,4,9] = [[1,9,7,15,17,16,11,14]] ∧
    prefixPredecessors [1,9,7,15,17,16,11,14] = [] ∧
    prefixPredecessors [2,18,15,11,16,14,4,14] = [[1,9,7,15,17,16,11,16]] ∧
    prefixPredecessors [1,9,7,15,17,16,11,16] = [] ∧
    prefixPredecessors [11,15,5,10,9,0,11,0] = [[5,17,12,4,9,10,5,0]] ∧
    prefixPredecessors [5,17,12,4,9,10,5,0] = [[2,18,15,11,14,4,12,9]] ∧
    prefixPredecessors [2,18,15,11,14,4,12,9] = [[1,9,7,15,16,11,15,14]] ∧
    prefixPredecessors [1,9,7,15,16,11,15,14] = [] ∧
    prefixPredecessors [11,15,5,10,9,0,11,9] = [[5,17,12,4,9,10,5,4],[5,17,12,4,14,9,15,4],[5,17,12,4,14,9,15,9]] ∧
    prefixPredecessors [5,17,12,4,9,10,5,4] = [[2,18,15,11,14,4,12,11]] ∧
    prefixPredecessors [2,18,15,11,14,4,12,11] = [[1,9,7,15,16,11,15,15]] ∧
    prefixPredecessors [1,9,7,15,16,11,15,15] = [] ∧
    prefixPredecessors [5,17,12,4,14,9,15,4] = [[2,18,15,11,16,14,7,2]] ∧
    prefixPredecessors [2,18,15,11,16,14,7,2] = [[1,9,7,15,17,16,13,0]] ∧
    prefixPredecessors [1,9,7,15,17,16,13,0] = [] ∧
    prefixPredecessors [5,17,12,4,14,9,15,9] = [[2,18,15,11,16,14,7,4]] ∧
    prefixPredecessors [2,18,15,11,16,14,7,4] = [[1,9,7,15,17,16,13,1]] ∧
    prefixPredecessors [1,9,7,15,17,16,13,1] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,2,0] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,11,0] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,11,9] = [] ∧
    prefixPredecessors [9,14,6,6,3,0,10,17] = [[4,17,2,13,1,0,5,8]] ∧
    prefixPredecessors [4,17,2,13,1,0,5,8] = [[2,8,11,6,0,10,2,4]] ∧
    prefixPredecessors [2,8,11,6,0,10,2,4] = [[11,6,5,10,9,0,2,2],[11,6,5,10,9,0,2,11],[11,6,5,10,9,0,11,2],[11,6,5,10,9,0,11,11],[11,6,14,10,9,0,2,2],[11,6,14,10,9,0,2,11],[11,6,14,10,9,0,11,2],[11,6,14,10,9,0,11,11],[11,15,5,10,9,0,2,2],[11,15,5,10,9,0,2,11],[11,15,5,10,9,0,11,2],[11,15,5,10,9,0,11,11],[11,15,14,10,9,0,2,2],[11,15,14,10,9,0,2,11],[11,15,14,10,9,0,11,2],[11,15,14,10,9,0,11,11]] ∧
    prefixPredecessors [11,6,5,10,9,0,2,2] = [[5,13,2,5,4,10,0,11]] ∧
    prefixPredecessors [5,13,2,5,4,10,0,11] = [] ∧
    prefixPredecessors [11,6,5,10,9,0,2,11] = [[5,13,2,5,4,10,0,15]] ∧
    prefixPredecessors [5,13,2,5,4,10,0,15] = [] ∧
    prefixPredecessors [11,6,5,10,9,0,11,2] = [[5,13,2,5,4,10,5,1]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_06 :
    prefixPredecessors [5,13,2,5,4,10,5,1] = [[2,16,10,12,1,15,2,0]] ∧
    prefixPredecessors [11,6,5,10,9,0,11,11] = [[5,13,2,5,4,10,5,5]] ∧
    prefixPredecessors [5,13,2,5,4,10,5,5] = [[2,16,10,12,1,15,2,2]] ∧
    prefixPredecessors [11,6,14,10,9,0,2,2] = [[5,13,6,15,4,0,1,1]] ∧
    prefixPredecessors [5,13,6,15,4,0,1,1] = [[2,16,12,17,1,10,0,0]] ∧
    prefixPredecessors [11,6,14,10,9,0,2,11] = [[5,13,6,15,4,0,1,5]] ∧
    prefixPredecessors [5,13,6,15,4,0,1,5] = [[2,16,12,17,1,10,0,2]] ∧
    prefixPredecessors [2,16,12,17,1,10,0,2] = [[1,8,6,8,10,14,9,10]] ∧
    prefixPredecessors [1,8,6,8,10,14,9,10] = [] ∧
    prefixPredecessors [11,6,14,10,9,0,11,2] = [[5,13,6,15,4,0,5,11]] ∧
    prefixPredecessors [5,13,6,15,4,0,5,11] = [[2,16,12,17,1,10,2,5]] ∧
    prefixPredecessors [11,6,14,10,9,0,11,11] = [[5,13,6,15,4,0,5,15]] ∧
    prefixPredecessors [5,13,6,15,4,0,5,15] = [[2,16,12,17,1,10,2,7]] ∧
    prefixPredecessors [11,15,5,10,9,0,2,2] = [[5,17,12,4,9,10,0,11],[5,17,12,4,14,9,10,10]] ∧
    prefixPredecessors [5,17,12,4,9,10,0,11] = [[2,18,15,11,14,4,10,5]] ∧
    prefixPredecessors [2,18,15,11,14,4,10,5] = [[1,9,7,15,16,11,14,12]] ∧
    prefixPredecessors [1,9,7,15,16,11,14,12] = [] ∧
    prefixPredecessors [5,17,12,4,14,9,10,10] = [[2,18,15,11,16,14,4,15]] ∧
    prefixPredecessors [2,18,15,11,16,14,4,15] = [[1,9,7,15,17,16,11,17]] ∧
    prefixPredecessors [1,9,7,15,17,16,11,17] = [] ∧
    prefixPredecessors [11,15,5,10,9,0,2,11] = [[5,17,12,4,9,10,0,15],[5,17,12,4,14,9,10,15]] ∧
    prefixPredecessors [5,17,12,4,9,10,0,15] = [[2,18,15,11,14,4,10,7]] ∧
    prefixPredecessors [2,18,15,11,14,4,10,7] = [[1,9,7,15,16,11,14,13]] ∧
    prefixPredecessors [1,9,7,15,16,11,14,13] = [] ∧
    prefixPredecessors [5,17,12,4,14,9,10,15] = [[2,18,15,11,16,14,4,17]] ∧
    prefixPredecessors [2,18,15,11,16,14,4,17] = [[1,9,7,15,17,16,11,18]] ∧
    prefixPredecessors [1,9,7,15,17,16,11,18] = [] ∧
    prefixPredecessors [11,15,5,10,9,0,11,2] = [[5,17,12,4,9,10,5,1],[5,17,12,4,14,9,15,0]] ∧
    prefixPredecessors [5,17,12,4,9,10,5,1] = [[2,18,15,11,14,4,12,10]] ∧
    prefixPredecessors [2,18,15,11,14,4,12,10] = [[1,9,7,15,16,11,15,14]] ∧
    prefixPredecessors [5,17,12,4,14,9,15,0] = [[2,18,15,11,16,14,7,0]] ∧
    prefixPredecessors [2,18,15,11,16,14,7,0] = [] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_07 :
    prefixPredecessors [11,15,5,10,9,0,11,11] = [[5,17,12,4,9,10,5,5],[5,17,12,4,14,9,15,5]] ∧
    prefixPredecessors [5,17,12,4,9,10,5,5] = [[2,18,15,11,14,4,12,12]] ∧
    prefixPredecessors [2,18,15,11,14,4,12,12] = [[1,9,7,15,16,11,15,15]] ∧
    prefixPredecessors [5,17,12,4,14,9,15,5] = [[2,18,15,11,16,14,7,2]] ∧
    prefixPredecessors [11,15,14,10,9,0,2,2] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,2,11] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,11,2] = [] ∧
    prefixPredecessors [11,15,14,10,9,0,11,11] = [] ∧
    prefixPredecessors [9,14,6,6,12,0,1,8] = [[4,17,2,13,5,10,0,4]] ∧
    prefixPredecessors [4,17,2,13,5,10,0,4] = [] ∧
    prefixPredecessors [9,14,6,6,12,0,1,17] = [[4,17,2,13,5,10,0,8]] ∧
    prefixPredecessors [4,17,2,13,5,10,0,8] = [] ∧
    prefixPredecessors [9,14,6,6,12,0,10,8] = [[4,17,2,13,5,10,4,14]] ∧
    prefixPredecessors [4,17,2,13,5,10,4,14] = [[2,8,11,6,2,15,1,17]] ∧
    prefixPredecessors [2,8,11,6,2,15,1,17] = [[1,4,5,13,0,17,10,8]] ∧
    prefixPredecessors [1,4,5,13,0,17,10,8] = [] ∧
    prefixPredecessors [9,14,6,6,12,0,10,17] = [[4,17,2,13,5,10,4,18]] ∧
    prefixPredecessors [4,17,2,13,5,10,4,18] = [] ∧
    prefixPredecessors [9,14,6,6,12,9,10,8] = [[4,17,2,13,5,9,15,3],[4,17,2,13,5,14,14,13],[18,5,1,5,7,2,8,0],[18,5,1,5,7,2,17,0],[18,5,1,5,7,2,17,9],[18,5,1,5,7,11,8,0],[18,5,1,5,7,11,17,0],[18,5,1,5,7,11,17,9],[18,5,1,5,16,2,8,0],[18,5,1,5,16,2,17,0],[18,5,1,5,16,2,17,9],[18,5,1,5,16,11,8,0],[18,5,1,5,16,11,17,0],[18,5,1,5,16,11,17,9],[18,5,1,14,7,2,8,0],[18,5,1,14,7,2,17,0],[18,5,1,14,7,2,17,9],[18,5,1,14,7,11,8,0],[18,5,1,14,7,11,17,0],[18,5,1,14,7,11,17,9],[18,5,1,14,16,2,8,0],[18,5,1,14,16,2,17,0],[18,5,1,14,16,2,17,9],[18,5,1,14,16,11,8,0],[18,5,1,14,16,11,17,0],[18,5,1,14,16,11,17,9],[18,5,10,5,7,2,8,0],[18,5,10,5,7,2,17,0],[18,5,10,5,7,2,17,9],[18,5,10,5,7,11,8,0],[18,5,10,5,7,11,17,0],[18,5,10,5,7,11,17,9],[18,5,10,5,16,2,8,0],[18,5,10,5,16,2,17,0],[18,5,10,5,16,2,17,9],[18,5,10,5,16,11,8,0],[18,5,10,5,16,11,17,0],[18,5,10,5,16,11,17,9],[18,5,10,14,7,2,8,0],[18,5,10,14,7,2,17,0],[18,5,10,14,7,2,17,9],[18,5,10,14,7,11,8,0],[18,5,10,14,7,11,17,0],[18,5,10,14,7,11,17,9],[18,5,10,14,16,2,8,0],[18,5,10,14,16,2,17,0],[18,5,10,14,16,2,17,9],[18,5,10,14,16,11,8,0],[18,5,10,14,16,11,17,0],[18,5,10,14,16,11,17,9],[18,14,1,5,7,2,8,0],[18,14,1,5,7,2,17,0],[18,14,1,5,7,2,17,9],[18,14,1,5,7,11,8,0],[18,14,1,5,7,11,17,0],[18,14,1,5,7,11,17,9],[18,14,1,5,16,2,8,0],[18,14,1,5,16,2,17,0],[18,14,1,5,16,2,17,9],[18,14,1,5,16,11,8,0],[18,14,1,5,16,11,17,0],[18,14,1,5,16,11,17,9],[18,14,1,14,7,2,8,0],[18,14,1,14,7,2,17,0],[18,14,1,14,7,2,17,9],[18,14,1,14,7,11,8,0],[18,14,1,14,7,11,17,0],[18,14,1,14,7,11,17,9],[18,14,1,14,16,2,8,0],[18,14,1,14,16,2,17,0],[18,14,1,14,16,2,17,9],[18,14,1,14,16,11,8,0],[18,14,1,14,16,11,17,0],[18,14,1,14,16,11,17,9],[18,14,10,5,7,2,8,0],[18,14,10,5,7,2,17,0],[18,14,10,5,7,2,17,9],[18,14,10,5,7,11,8,0],[18,14,10,5,7,11,17,0],[18,14,10,5,7,11,17,9],[18,14,10,5,16,2,8,0],[18,14,10,5,16,2,17,0],[18,14,10,5,16,2,17,9],[18,14,10,5,16,11,8,0],[18,14,10,5,16,11,17,0],[18,14,10,5,16,11,17,9],[18,14,10,14,7,2,8,0],[18,14,10,14,7,2,17,0],[18,14,10,14,7,2,17,9],[18,14,10,14,7,11,8,0],[18,14,10,14,7,11,17,0],[18,14,10,14,7,11,17,9],[18,14,10,14,16,2,8,0],[18,14,10,14,16,2,17,0],[18,14,10,14,16,2,17,9],[18,14,10,14,16,11,8,0],[18,14,10,14,16,11,17,0],[18,14,10,14,16,11,17,9]] ∧
    prefixPredecessors [4,17,2,13,5,9,15,3] = [[2,8,11,6,2,9,17,11],[2,8,11,6,2,14,17,1]] ∧
    prefixPredecessors [2,8,11,6,2,9,17,11] = [[1,4,5,13,0,9,18,15],[1,4,5,13,0,14,18,5],[11,6,5,1,1,8,9,2],[11,6,5,1,1,8,18,2],[11,6,5,1,1,8,18,11],[11,6,5,1,1,17,18,2],[11,6,5,1,1,17,18,11],[11,6,5,1,10,8,9,2],[11,6,5,1,10,8,18,2],[11,6,5,1,10,8,18,11],[11,6,5,1,10,17,18,2],[11,6,5,1,10,17,18,11],[11,6,5,10,1,8,9,2],[11,6,5,10,1,8,18,2],[11,6,5,10,1,8,18,11],[11,6,5,10,1,17,18,2],[11,6,5,10,1,17,18,11],[11,6,5,10,10,8,9,2],[11,6,5,10,10,8,18,2],[11,6,5,10,10,8,18,11],[11,6,5,10,10,17,18,2],[11,6,5,10,10,17,18,11],[11,6,14,1,1,8,9,2],[11,6,14,1,1,8,18,2],[11,6,14,1,1,8,18,11],[11,6,14,1,1,17,18,2],[11,6,14,1,1,17,18,11],[11,6,14,1,10,8,9,2],[11,6,14,1,10,8,18,2],[11,6,14,1,10,8,18,11],[11,6,14,1,10,17,18,2],[11,6,14,1,10,17,18,11],[11,6,14,10,1,8,9,2],[11,6,14,10,1,8,18,2],[11,6,14,10,1,8,18,11],[11,6,14,10,1,17,18,2],[11,6,14,10,1,17,18,11],[11,6,14,10,10,8,9,2],[11,6,14,10,10,8,18,2],[11,6,14,10,10,8,18,11],[11,6,14,10,10,17,18,2],[11,6,14,10,10,17,18,11],[11,15,5,1,1,8,9,2],[11,15,5,1,1,8,18,2],[11,15,5,1,1,8,18,11],[11,15,5,1,1,17,18,2],[11,15,5,1,1,17,18,11],[11,15,5,1,10,8,9,2],[11,15,5,1,10,8,18,2],[11,15,5,1,10,8,18,11],[11,15,5,1,10,17,18,2],[11,15,5,1,10,17,18,11],[11,15,5,10,1,8,9,2],[11,15,5,10,1,8,18,2],[11,15,5,10,1,8,18,11],[11,15,5,10,1,17,18,2],[11,15,5,10,1,17,18,11],[11,15,5,10,10,8,9,2],[11,15,5,10,10,8,18,2],[11,15,5,10,10,8,18,11],[11,15,5,10,10,17,18,2],[11,15,5,10,10,17,18,11],[11,15,14,1,1,8,9,2],[11,15,14,1,1,8,18,2],[11,15,14,1,1,8,18,11],[11,15,14,1,1,17,18,2],[11,15,14,1,1,17,18,11],[11,15,14,1,10,8,9,2],[11,15,14,1,10,8,18,2],[11,15,14,1,10,8,18,11],[11,15,14,1,10,17,18,2],[11,15,14,1,10,17,18,11],[11,15,14,10,1,8,9,2],[11,15,14,10,1,8,18,2],[11,15,14,10,1,8,18,11],[11,15,14,10,1,17,18,2],[11,15,14,10,1,17,18,11],[11,15,14,10,10,8,9,2],[11,15,14,10,10,8,18,2],[11,15,14,10,10,8,18,11],[11,15,14,10,10,17,18,2],[11,15,14,10,10,17,18,11]] ∧
    prefixPredecessors [1,4,5,13,0,9,18,15] = [] ∧
    prefixPredecessors [1,4,5,13,0,14,18,5] = [] ∧
    prefixPredecessors [11,6,5,1,1,8,9,2] = [[5,13,2,0,10,13,14,0]] ∧
    prefixPredecessors [5,13,2,0,10,13,14,0] = [[2,16,10,9,14,16,6,10]] ∧
    prefixPredecessors [2,16,10,9,14,16,6,10] = [[1,8,5,4,17,7,13,4]] ∧
    prefixPredecessors [1,8,5,4,17,7,13,4] = [] ∧
    prefixPredecessors [11,6,5,1,1,8,18,2] = [[5,13,2,0,10,13,18,10]] ∧
    prefixPredecessors [5,13,2,0,10,13,18,10] = [[2,16,10,9,14,16,8,15]] ∧
    prefixPredecessors [2,16,10,9,14,16,8,15] = [[1,8,5,4,17,7,14,7]] ∧
    prefixPredecessors [1,8,5,4,17,7,14,7] = [] ∧
    prefixPredecessors [11,6,5,1,1,8,18,11] = [[5,13,2,0,10,13,18,15]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_08 :
    prefixPredecessors [5,13,2,0,10,13,18,15] = [[2,16,10,9,14,16,8,17]] ∧
    prefixPredecessors [2,16,10,9,14,16,8,17] = [[1,8,5,4,17,7,14,8]] ∧
    prefixPredecessors [1,8,5,4,17,7,14,8] = [] ∧
    prefixPredecessors [11,6,5,1,1,17,18,2] = [[5,13,2,0,10,18,8,11]] ∧
    prefixPredecessors [5,13,2,0,10,18,8,11] = [[2,16,10,9,14,18,13,15]] ∧
    prefixPredecessors [2,16,10,9,14,18,13,15] = [[1,8,5,4,17,8,16,17]] ∧
    prefixPredecessors [1,8,5,4,17,8,16,17] = [] ∧
    prefixPredecessors [11,6,5,1,1,17,18,11] = [[5,13,2,0,10,18,8,15]] ∧
    prefixPredecessors [5,13,2,0,10,18,8,15] = [[2,16,10,9,14,18,13,17]] ∧
    prefixPredecessors [2,16,10,9,14,18,13,17] = [[1,8,5,4,17,8,16,18]] ∧
    prefixPredecessors [1,8,5,4,17,8,16,18] = [] ∧
    prefixPredecessors [11,6,5,1,10,8,9,2] = [[5,13,2,0,15,3,9,11],[5,13,2,0,15,3,14,10]] ∧
    prefixPredecessors [5,13,2,0,15,3,9,11] = [[2,16,10,9,17,1,4,15]] ∧
    prefixPredecessors [2,16,10,9,17,1,4,15] = [[1,8,5,4,18,10,1,17]] ∧
    prefixPredecessors [1,8,5,4,18,10,1,17] = [] ∧
    prefixPredecessors [5,13,2,0,15,3,14,10] = [[2,16,10,9,17,1,7,5]] ∧
    prefixPredecessors [2,16,10,9,17,1,7,5] = [[1,8,5,4,18,10,3,2]] ∧
    prefixPredecessors [1,8,5,4,18,10,3,2] = [] ∧
    prefixPredecessors [11,6,5,1,10,8,18,2] = [] ∧
    prefixPredecessors [11,6,5,1,10,8,18,11] = [] ∧
    prefixPredecessors [11,6,5,1,10,17,18,2] = [[5,13,2,0,15,8,9,1]] ∧
    prefixPredecessors [5,13,2,0,15,8,9,1] = [[2,16,10,9,17,3,9,10],[2,16,10,9,17,3,14,10]] ∧
    prefixPredecessors [2,16,10,9,17,3,9,10] = [[1,8,5,4,18,11,4,5],[1,8,5,4,18,11,9,4]] ∧
    prefixPredecessors [1,8,5,4,18,11,4,5] = [] ∧
    prefixPredecessors [1,8,5,4,18,11,9,4] = [] ∧
    prefixPredecessors [2,16,10,9,17,3,14,10] = [[1,8,5,4,18,11,6,15]] ∧
    prefixPredecessors [1,8,5,4,18,11,6,15] = [] ∧
    prefixPredecessors [11,6,5,1,10,17,18,11] = [[5,13,2,0,15,8,9,5]] ∧
    prefixPredecessors [5,13,2,0,15,8,9,5] = [[2,16,10,9,17,3,9,12],[2,16,10,9,17,3,14,12]] ∧
    prefixPredecessors [2,16,10,9,17,3,9,12] = [[1,8,5,4,18,11,4,6],[1,8,5,4,18,11,9,5]] ∧
    prefixPredecessors [1,8,5,4,18,11,4,6] = [] ∧
    prefixPredecessors [1,8,5,4,18,11,9,5] = [] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_09 :
    prefixPredecessors [2,16,10,9,17,3,14,12] = [[1,8,5,4,18,11,6,16]] ∧
    prefixPredecessors [1,8,5,4,18,11,6,16] = [] ∧
    prefixPredecessors [11,6,5,10,1,8,9,2] = [[5,13,2,5,0,14,4,1],[5,13,2,5,0,14,9,0]] ∧
    prefixPredecessors [5,13,2,5,0,14,4,1] = [] ∧
    prefixPredecessors [5,13,2,5,0,14,9,0] = [] ∧
    prefixPredecessors [11,6,5,10,1,8,18,2] = [[5,13,2,5,0,14,8,11]] ∧
    prefixPredecessors [5,13,2,5,0,14,8,11] = [] ∧
    prefixPredecessors [11,6,5,10,1,8,18,11] = [[5,13,2,5,0,14,8,15]] ∧
    prefixPredecessors [5,13,2,5,0,14,8,15] = [] ∧
    prefixPredecessors [11,6,5,10,1,17,18,2] = [[5,13,2,5,0,18,18,10]] ∧
    prefixPredecessors [5,13,2,5,0,18,18,10] = [] ∧
    prefixPredecessors [11,6,5,10,1,17,18,11] = [[5,13,2,5,0,18,18,15]] ∧
    prefixPredecessors [5,13,2,5,0,18,18,15] = [] ∧
    prefixPredecessors [11,6,5,10,10,8,9,2] = [[5,13,2,5,5,4,4,11]] ∧
    prefixPredecessors [5,13,2,5,5,4,4,11] = [[2,16,10,12,2,2,2,5]] ∧
    prefixPredecessors [2,16,10,12,2,2,2,5] = [[1,8,5,6,1,1,1,2]] ∧
    prefixPredecessors [1,8,5,6,1,1,1,2] = [] ∧
    prefixPredecessors [11,6,5,10,10,8,18,2] = [[5,13,2,5,5,4,9,1]] ∧
    prefixPredecessors [5,13,2,5,5,4,9,1] = [[2,16,10,12,2,2,4,10]] ∧
    prefixPredecessors [2,16,10,12,2,2,4,10] = [[1,8,5,6,1,1,2,5]] ∧
    prefixPredecessors [1,8,5,6,1,1,2,5] = [] ∧
    prefixPredecessors [11,6,5,10,10,8,18,11] = [[5,13,2,5,5,4,9,5]] ∧
    prefixPredecessors [5,13,2,5,5,4,9,5] = [[2,16,10,12,2,2,4,12]] ∧
    prefixPredecessors [2,16,10,12,2,2,4,12] = [[1,8,5,6,1,1,2,6]] ∧
    prefixPredecessors [1,8,5,6,1,1,2,6] = [] ∧
    prefixPredecessors [11,6,5,10,10,17,18,2] = [] ∧
    prefixPredecessors [11,6,5,10,10,17,18,11] = [] ∧
    prefixPredecessors [11,6,14,1,1,8,9,2] = [[5,13,6,10,10,3,9,11],[5,13,6,10,10,3,14,10]] ∧
    prefixPredecessors [5,13,6,10,10,3,9,11] = [[2,16,12,14,14,11,4,5],[2,16,12,14,14,11,9,5]] ∧
    prefixPredecessors [2,16,12,14,14,11,4,5] = [[1,8,6,7,7,5,12,2]] ∧
    prefixPredecessors [1,8,6,7,7,5,12,2] = [] ∧
    prefixPredecessors [2,16,12,14,14,11,9,5] = [[1,8,6,7,7,5,9,12],[1,8,6,7,7,5,14,12]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_10 :
    prefixPredecessors [1,8,6,7,7,5,9,12] = [] ∧
    prefixPredecessors [1,8,6,7,7,5,14,12] = [] ∧
    prefixPredecessors [5,13,6,10,10,3,14,10] = [[2,16,12,14,14,11,6,15]] ∧
    prefixPredecessors [2,16,12,14,14,11,6,15] = [[1,8,6,7,7,5,13,7]] ∧
    prefixPredecessors [1,8,6,7,7,5,13,7] = [] ∧
    prefixPredecessors [11,6,14,1,1,8,18,2] = [] ∧
    prefixPredecessors [11,6,14,1,1,8,18,11] = [] ∧
    prefixPredecessors [11,6,14,1,1,17,18,2] = [[5,13,6,10,10,8,9,1]] ∧
    prefixPredecessors [5,13,6,10,10,8,9,1] = [[2,16,12,14,14,13,14,0]] ∧
    prefixPredecessors [2,16,12,14,14,13,14,0] = [] ∧
    prefixPredecessors [11,6,14,1,1,17,18,11] = [[5,13,6,10,10,8,9,5]] ∧
    prefixPredecessors [5,13,6,10,10,8,9,5] = [[2,16,12,14,14,13,14,2]] ∧
    prefixPredecessors [2,16,12,14,14,13,14,2] = [[1,8,6,7,7,6,17,0]] ∧
    prefixPredecessors [1,8,6,7,7,6,17,0] = [] ∧
    prefixPredecessors [11,6,14,1,10,8,9,2] = [[5,13,6,10,14,13,14,0]] ∧
    prefixPredecessors [5,13,6,10,14,13,14,0] = [[2,16,12,14,16,16,6,10]] ∧
    prefixPredecessors [2,16,12,14,16,16,6,10] = [[1,8,6,7,8,8,3,5]] ∧
    prefixPredecessors [1,8,6,7,8,8,3,5] = [] ∧
    prefixPredecessors [11,6,14,1,10,8,18,2] = [[5,13,6,10,14,13,18,10]] ∧
    prefixPredecessors [5,13,6,10,14,13,18,10] = [[2,16,12,14,16,16,8,15]] ∧
    prefixPredecessors [2,16,12,14,16,16,8,15] = [[1,8,6,7,8,8,4,7]] ∧
    prefixPredecessors [1,8,6,7,8,8,4,7] = [] ∧
    prefixPredecessors [11,6,14,1,10,8,18,11] = [[5,13,6,10,14,13,18,15]] ∧
    prefixPredecessors [5,13,6,10,14,13,18,15] = [[2,16,12,14,16,16,8,17]] ∧
    prefixPredecessors [2,16,12,14,16,16,8,17] = [[1,8,6,7,8,8,4,8]] ∧
    prefixPredecessors [1,8,6,7,8,8,4,8] = [] ∧
    prefixPredecessors [11,6,14,1,10,17,18,2] = [[5,13,6,10,14,18,8,11]] ∧
    prefixPredecessors [5,13,6,10,14,18,8,11] = [[2,16,12,14,16,18,13,15]] ∧
    prefixPredecessors [2,16,12,14,16,18,13,15] = [[1,8,6,7,8,9,6,17]] ∧
    prefixPredecessors [1,8,6,7,8,9,6,17] = [] ∧
    prefixPredecessors [11,6,14,1,10,17,18,11] = [[5,13,6,10,14,18,8,15]] ∧
    prefixPredecessors [5,13,6,10,14,18,8,15] = [[2,16,12,14,16,18,13,17]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_11 :
    prefixPredecessors [2,16,12,14,16,18,13,17] = [[1,8,6,7,8,9,6,18]] ∧
    prefixPredecessors [1,8,6,7,8,9,6,18] = [] ∧
    prefixPredecessors [11,6,14,10,1,8,9,2] = [[5,13,6,15,0,4,4,11]] ∧
    prefixPredecessors [5,13,6,15,0,4,4,11] = [] ∧
    prefixPredecessors [11,6,14,10,1,8,18,2] = [[5,13,6,15,0,4,9,1]] ∧
    prefixPredecessors [5,13,6,15,0,4,9,1] = [] ∧
    prefixPredecessors [11,6,14,10,1,8,18,11] = [[5,13,6,15,0,4,9,5]] ∧
    prefixPredecessors [5,13,6,15,0,4,9,5] = [] ∧
    prefixPredecessors [11,6,14,10,1,17,18,2] = [] ∧
    prefixPredecessors [11,6,14,10,1,17,18,11] = [] ∧
    prefixPredecessors [11,6,14,10,10,8,9,2] = [[5,13,6,15,4,14,4,1],[5,13,6,15,4,14,9,0]] ∧
    prefixPredecessors [5,13,6,15,4,14,4,1] = [[2,16,12,17,1,17,1,10]] ∧
    prefixPredecessors [2,16,12,17,1,17,1,10] = [[1,8,6,8,10,18,0,5]] ∧
    prefixPredecessors [1,8,6,8,10,18,0,5] = [] ∧
    prefixPredecessors [5,13,6,15,4,14,9,0] = [[2,16,12,17,1,17,4,0]] ∧
    prefixPredecessors [2,16,12,17,1,17,4,0] = [[1,8,6,8,10,18,1,10]] ∧
    prefixPredecessors [1,8,6,8,10,18,1,10] = [] ∧
    prefixPredecessors [11,6,14,10,10,8,18,2] = [[5,13,6,15,4,14,8,11]] ∧
    prefixPredecessors [5,13,6,15,4,14,8,11] = [[2,16,12,17,1,17,3,15]] ∧
    prefixPredecessors [2,16,12,17,1,17,3,15] = [[1,8,6,8,10,18,1,7]] ∧
    prefixPredecessors [1,8,6,8,10,18,1,7] = [] ∧
    prefixPredecessors [11,6,14,10,10,8,18,11] = [[5,13,6,15,4,14,8,15]] ∧
    prefixPredecessors [5,13,6,15,4,14,8,15] = [[2,16,12,17,1,17,3,17]] ∧
    prefixPredecessors [2,16,12,17,1,17,3,17] = [[1,8,6,8,10,18,1,8]] ∧
    prefixPredecessors [1,8,6,8,10,18,1,8] = [] ∧
    prefixPredecessors [11,6,14,10,10,17,18,2] = [[5,13,6,15,4,18,18,10]] ∧
    prefixPredecessors [5,13,6,15,4,18,18,10] = [] ∧
    prefixPredecessors [11,6,14,10,10,17,18,11] = [[5,13,6,15,4,18,18,15]] ∧
    prefixPredecessors [5,13,6,15,4,18,18,15] = [] ∧
    prefixPredecessors [11,15,5,1,1,8,9,2] = [[5,17,12,0,0,14,4,1],[5,17,12,0,0,14,9,0]] ∧
    prefixPredecessors [5,17,12,0,0,14,4,1] = [[2,18,15,9,9,16,11,10]] ∧
    prefixPredecessors [2,18,15,9,9,16,11,10] = [[1,9,7,9,9,18,5,5],[1,9,7,9,14,17,15,4],[1,9,7,14,14,7,15,14]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_12 :
    prefixPredecessors [1,9,7,9,9,18,5,5] = [] ∧
    prefixPredecessors [1,9,7,9,14,17,15,4] = [] ∧
    prefixPredecessors [1,9,7,14,14,7,15,14] = [[10,17,9,4,9,17,7,7],[10,17,9,4,9,17,7,16],[10,17,9,4,9,17,16,7],[10,17,9,4,9,17,16,16]] ∧
    prefixPredecessors [10,17,9,4,9,17,7,7] = [[5,8,9,12,4,8,13,13],[5,8,9,12,9,8,3,13],[5,8,14,11,14,8,3,13]] ∧
    prefixPredecessors [5,8,9,12,4,8,13,13] = [[2,14,4,6,2,4,6,16],[2,14,9,5,12,3,16,16]] ∧
    prefixPredecessors [2,14,4,6,2,4,6,16] = [[1,7,2,3,1,2,3,8]] ∧
    prefixPredecessors [2,14,9,5,12,3,16,16] = [[1,7,4,12,15,11,7,18]] ∧
    prefixPredecessors [5,8,9,12,9,8,3,13] = [[2,14,4,6,4,14,1,6],[2,14,9,5,9,14,1,6],[2,14,9,5,14,13,11,6]] ∧
    prefixPredecessors [2,14,4,6,4,14,1,6] = [[1,7,2,3,2,7,0,13]] ∧
    prefixPredecessors [2,14,9,5,9,14,1,6] = [[1,7,4,12,14,6,10,12]] ∧
    prefixPredecessors [2,14,9,5,14,13,11,6] = [[1,7,4,12,16,16,5,3]] ∧
    prefixPredecessors [5,8,14,11,14,8,3,13] = [[2,14,6,15,16,13,11,6]] ∧
    prefixPredecessors [2,14,6,15,16,13,11,6] = [[1,7,3,7,18,6,5,13]] ∧
    prefixPredecessors [10,17,9,4,9,17,7,16] = [[5,8,9,12,4,8,13,17],[5,8,9,12,9,8,3,18],[5,8,14,11,14,8,3,18]] ∧
    prefixPredecessors [5,8,9,12,4,8,13,17] = [[2,14,4,6,2,4,6,18],[2,14,9,5,12,3,16,18]] ∧
    prefixPredecessors [2,14,4,6,2,4,6,18] = [[1,7,2,3,1,2,3,9]] ∧
    prefixPredecessors [2,14,9,5,12,3,16,18] = [] ∧
    prefixPredecessors [5,8,9,12,9,8,3,18] = [[2,14,4,6,4,14,1,9],[2,14,9,5,9,14,1,9],[2,14,9,5,14,13,11,8]] ∧
    prefixPredecessors [2,14,4,6,4,14,1,9] = [[1,7,2,3,2,7,0,9],[1,7,2,3,2,7,0,14]] ∧
    prefixPredecessors [2,14,9,5,9,14,1,9] = [[1,7,4,12,14,6,10,14]] ∧
    prefixPredecessors [2,14,9,5,14,13,11,8] = [[1,7,4,12,16,16,5,4]] ∧
    prefixPredecessors [5,8,14,11,14,8,3,18] = [[2,14,6,15,16,13,11,8]] ∧
    prefixPredecessors [2,14,6,15,16,13,11,8] = [[1,7,3,7,18,6,5,14]] ∧
    prefixPredecessors [10,17,9,4,9,17,16,7] = [[5,8,9,12,4,8,18,3],[5,8,9,12,9,8,8,3],[5,8,14,11,14,8,8,3]] ∧
    prefixPredecessors [5,8,9,12,4,8,18,3] = [[2,14,4,6,2,4,9,1]] ∧
    prefixPredecessors [2,14,4,6,2,4,9,1] = [[1,7,2,3,1,2,4,10]] ∧
    prefixPredecessors [5,8,9,12,9,8,8,3] = [[2,14,4,6,4,14,3,11],[2,14,9,5,9,14,3,11],[2,14,9,5,14,13,13,11],[14,3,6,6,3,5,3,0],[14,3,6,6,3,5,12,0],[14,3,6,6,3,5,12,9],[14,3,6,6,3,14,3,0],[14,3,6,6,3,14,12,0],[14,3,6,6,3,14,12,9],[14,3,6,6,12,5,3,0],[14,3,6,6,12,5,12,0],[14,3,6,6,12,5,12,9],[14,3,6,6,12,14,3,0],[14,3,6,6,12,14,12,0],[14,3,6,6,12,14,12,9],[14,3,6,15,3,5,3,0],[14,3,6,15,3,5,12,0],[14,3,6,15,3,5,12,9],[14,3,6,15,3,14,3,0],[14,3,6,15,3,14,12,0],[14,3,6,15,3,14,12,9],[14,3,6,15,12,5,3,0],[14,3,6,15,12,5,12,0],[14,3,6,15,12,5,12,9],[14,3,6,15,12,14,3,0],[14,3,6,15,12,14,12,0],[14,3,6,15,12,14,12,9],[14,3,15,6,3,5,3,0],[14,3,15,6,3,5,12,0],[14,3,15,6,3,5,12,9],[14,3,15,6,3,14,3,0],[14,3,15,6,3,14,12,0],[14,3,15,6,3,14,12,9],[14,3,15,6,12,5,3,0],[14,3,15,6,12,5,12,0],[14,3,15,6,12,5,12,9],[14,3,15,6,12,14,3,0],[14,3,15,6,12,14,12,0],[14,3,15,6,12,14,12,9],[14,3,15,15,3,5,3,0],[14,3,15,15,3,5,12,0],[14,3,15,15,3,5,12,9],[14,3,15,15,3,14,3,0],[14,3,15,15,3,14,12,0],[14,3,15,15,3,14,12,9],[14,3,15,15,12,5,3,0],[14,3,15,15,12,5,12,0],[14,3,15,15,12,5,12,9],[14,3,15,15,12,14,3,0],[14,3,15,15,12,14,12,0],[14,3,15,15,12,14,12,9],[14,12,6,6,3,5,3,0],[14,12,6,6,3,5,12,0],[14,12,6,6,3,5,12,9],[14,12,6,6,3,14,3,0],[14,12,6,6,3,14,12,0],[14,12,6,6,3,14,12,9],[14,12,6,6,12,5,3,0],[14,12,6,6,12,5,12,0],[14,12,6,6,12,5,12,9],[14,12,6,6,12,14,3,0],[14,12,6,6,12,14,12,0],[14,12,6,6,12,14,12,9],[14,12,6,15,3,5,3,0],[14,12,6,15,3,5,12,0],[14,12,6,15,3,5,12,9],[14,12,6,15,3,14,3,0],[14,12,6,15,3,14,12,0],[14,12,6,15,3,14,12,9],[14,12,6,15,12,5,3,0],[14,12,6,15,12,5,12,0],[14,12,6,15,12,5,12,9],[14,12,6,15,12,14,3,0],[14,12,6,15,12,14,12,0],[14,12,6,15,12,14,12,9],[14,12,15,6,3,5,3,0],[14,12,15,6,3,5,12,0],[14,12,15,6,3,5,12,9],[14,12,15,6,3,14,3,0],[14,12,15,6,3,14,12,0],[14,12,15,6,3,14,12,9],[14,12,15,6,12,5,3,0],[14,12,15,6,12,5,12,0],[14,12,15,6,12,5,12,9],[14,12,15,6,12,14,3,0],[14,12,15,6,12,14,12,0],[14,12,15,6,12,14,12,9],[14,12,15,15,3,5,3,0],[14,12,15,15,3,5,12,0],[14,12,15,15,3,5,12,9],[14,12,15,15,3,14,3,0],[14,12,15,15,3,14,12,0],[14,12,15,15,3,14,12,9],[14,12,15,15,12,5,3,0],[14,12,15,15,12,5,12,0],[14,12,15,15,12,5,12,9],[14,12,15,15,12,14,3,0],[14,12,15,15,12,14,12,0],[14,12,15,15,12,14,12,9]] ∧
    prefixPredecessors [2,14,4,6,4,14,3,11] = [[1,7,2,3,2,7,1,15]] ∧
    prefixPredecessors [2,14,9,5,9,14,3,11] = [[1,7,4,12,14,6,11,15]] ∧
    prefixPredecessors [2,14,9,5,14,13,13,11] = [[1,7,4,12,16,16,6,5]] ∧
    prefixPredecessors [14,3,6,6,3,5,3,0] = [[7,1,13,2,11,12,1,0]] ∧
    prefixPredecessors [14,3,6,6,3,5,12,0] = [[7,1,13,2,11,12,5,10]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_13 :
    prefixPredecessors [14,3,6,6,3,5,12,9] = [[7,1,13,2,11,12,5,9],[7,1,13,2,11,12,5,14]] ∧
    prefixPredecessors [14,3,6,6,3,14,3,0] = [] ∧
    prefixPredecessors [14,3,6,6,3,14,12,0] = [[7,1,13,2,11,16,15,9]] ∧
    prefixPredecessors [14,3,6,6,3,14,12,9] = [[7,1,13,2,11,16,15,14]] ∧
    prefixPredecessors [14,3,6,6,12,5,3,0] = [[7,1,13,2,16,2,1,10]] ∧
    prefixPredecessors [14,3,6,6,12,5,12,0] = [[7,1,13,2,16,2,6,0]] ∧
    prefixPredecessors [14,3,6,6,12,5,12,9] = [[7,1,13,2,16,2,6,4]] ∧
    prefixPredecessors [14,3,6,6,12,14,3,0] = [[7,1,13,2,16,6,11,9]] ∧
    prefixPredecessors [14,3,6,6,12,14,12,0] = [] ∧
    prefixPredecessors [14,3,6,6,12,14,12,9] = [[7,1,13,2,16,6,16,4],[7,1,13,2,16,6,16,9]] ∧
    prefixPredecessors [14,3,6,15,3,5,3,0] = [] ∧
    prefixPredecessors [14,3,6,15,3,5,12,0] = [[7,1,13,7,1,12,15,9]] ∧
    prefixPredecessors [14,3,6,15,3,5,12,9] = [[7,1,13,7,1,12,15,14]] ∧
    prefixPredecessors [14,3,6,15,3,14,3,0] = [[7,1,13,7,1,17,1,0]] ∧
    prefixPredecessors [14,3,6,15,3,14,12,0] = [[7,1,13,7,1,17,5,10]] ∧
    prefixPredecessors [14,3,6,15,3,14,12,9] = [[7,1,13,7,1,17,5,9],[7,1,13,7,1,17,5,14]] ∧
    prefixPredecessors [14,3,6,15,12,5,3,0] = [[7,1,13,7,6,2,11,9]] ∧
    prefixPredecessors [14,3,6,15,12,5,12,0] = [] ∧
    prefixPredecessors [14,3,6,15,12,5,12,9] = [[7,1,13,7,6,2,16,4],[7,1,13,7,6,2,16,9]] ∧
    prefixPredecessors [14,3,6,15,12,14,3,0] = [[7,1,13,7,6,7,1,10]] ∧
    prefixPredecessors [14,3,6,15,12,14,12,0] = [[7,1,13,7,6,7,6,0]] ∧
    prefixPredecessors [14,3,6,15,12,14,12,9] = [[7,1,13,7,6,7,6,4]] ∧
    prefixPredecessors [14,3,15,6,3,5,3,0] = [[7,1,17,12,11,2,1,10]] ∧
    prefixPredecessors [14,3,15,6,3,5,12,0] = [[7,1,17,12,11,2,6,0]] ∧
    prefixPredecessors [14,3,15,6,3,5,12,9] = [[7,1,17,12,11,2,6,4]] ∧
    prefixPredecessors [14,3,15,6,3,14,3,0] = [[7,1,17,12,11,6,11,9]] ∧
    prefixPredecessors [14,3,15,6,3,14,12,0] = [] ∧
    prefixPredecessors [14,3,15,6,3,14,12,9] = [[7,1,17,12,11,6,16,4],[7,1,17,12,11,6,16,9]] ∧
    prefixPredecessors [14,3,15,6,12,5,3,0] = [[7,1,17,12,15,12,1,0]] ∧
    prefixPredecessors [14,3,15,6,12,5,12,0] = [[7,1,17,12,15,12,5,10]] ∧
    prefixPredecessors [14,3,15,6,12,5,12,9] = [[7,1,17,12,15,12,5,9],[7,1,17,12,15,12,5,14]] ∧
    prefixPredecessors [14,3,15,6,12,14,3,0] = [] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_14 :
    prefixPredecessors [14,3,15,6,12,14,12,0] = [[7,1,17,12,15,16,15,9]] ∧
    prefixPredecessors [14,3,15,6,12,14,12,9] = [[7,1,17,12,15,16,15,14]] ∧
    prefixPredecessors [14,3,15,15,3,5,3,0] = [[7,1,17,17,1,2,11,9]] ∧
    prefixPredecessors [14,3,15,15,3,5,12,0] = [] ∧
    prefixPredecessors [14,3,15,15,3,5,12,9] = [[7,1,17,17,1,2,16,4],[7,1,17,17,1,2,16,9]] ∧
    prefixPredecessors [14,3,15,15,3,14,3,0] = [[7,1,17,17,1,7,1,10]] ∧
    prefixPredecessors [14,3,15,15,3,14,12,0] = [[7,1,17,17,1,7,6,0]] ∧
    prefixPredecessors [14,3,15,15,3,14,12,9] = [[7,1,17,17,1,7,6,4]] ∧
    prefixPredecessors [14,3,15,15,12,5,3,0] = [] ∧
    prefixPredecessors [14,3,15,15,12,5,12,0] = [[7,1,17,17,5,12,15,9]] ∧
    prefixPredecessors [14,3,15,15,12,5,12,9] = [[7,1,17,17,5,12,15,14]] ∧
    prefixPredecessors [14,3,15,15,12,14,3,0] = [[7,1,17,17,5,17,1,0]] ∧
    prefixPredecessors [14,3,15,15,12,14,12,0] = [[7,1,17,17,5,17,5,10]] ∧
    prefixPredecessors [14,3,15,15,12,14,12,9] = [[7,1,17,17,5,17,5,9],[7,1,17,17,5,17,5,14]] ∧
    prefixPredecessors [14,12,6,6,3,5,3,0] = [] ∧
    prefixPredecessors [14,12,6,6,3,5,12,0] = [[7,6,3,3,1,12,15,9]] ∧
    prefixPredecessors [14,12,6,6,3,5,12,9] = [[7,6,3,3,1,12,15,14]] ∧
    prefixPredecessors [14,12,6,6,3,14,3,0] = [[7,6,3,3,1,17,1,0]] ∧
    prefixPredecessors [14,12,6,6,3,14,12,0] = [[7,6,3,3,1,17,5,10]] ∧
    prefixPredecessors [14,12,6,6,3,14,12,9] = [[7,6,3,3,1,17,5,9],[7,6,3,3,1,17,5,14]] ∧
    prefixPredecessors [14,12,6,6,12,5,3,0] = [[7,6,3,3,6,2,11,9]] ∧
    prefixPredecessors [14,12,6,6,12,5,12,0] = [] ∧
    prefixPredecessors [14,12,6,6,12,5,12,9] = [[7,6,3,3,6,2,16,4],[7,6,3,3,6,2,16,9]] ∧
    prefixPredecessors [14,12,6,6,12,14,3,0] = [[7,6,3,3,6,7,1,10]] ∧
    prefixPredecessors [14,12,6,6,12,14,12,0] = [[7,6,3,3,6,7,6,0]] ∧
    prefixPredecessors [14,12,6,6,12,14,12,9] = [[7,6,3,3,6,7,6,4]] ∧
    prefixPredecessors [14,12,6,15,3,5,3,0] = [[7,6,3,7,11,12,1,0]] ∧
    prefixPredecessors [14,12,6,15,3,5,12,0] = [[7,6,3,7,11,12,5,10]] ∧
    prefixPredecessors [14,12,6,15,3,5,12,9] = [[7,6,3,7,11,12,5,9],[7,6,3,7,11,12,5,14]] ∧
    prefixPredecessors [14,12,6,15,3,14,3,0] = [] ∧
    prefixPredecessors [14,12,6,15,3,14,12,0] = [[7,6,3,7,11,16,15,9]] ∧
    prefixPredecessors [14,12,6,15,3,14,12,9] = [[7,6,3,7,11,16,15,14]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem rows_15 :
    prefixPredecessors [14,12,6,15,12,5,3,0] = [[7,6,3,7,16,2,1,10]] ∧
    prefixPredecessors [14,12,6,15,12,5,12,0] = [[7,6,3,7,16,2,6,0]] ∧
    prefixPredecessors [14,12,6,15,12,5,12,9] = [[7,6,3,7,16,2,6,4]] ∧
    prefixPredecessors [14,12,6,15,12,14,3,0] = [[7,6,3,7,16,6,11,9]] ∧
    prefixPredecessors [14,12,6,15,12,14,12,0] = [] ∧
    prefixPredecessors [14,12,6,15,12,14,12,9] = [[7,6,3,7,16,6,16,4],[7,6,3,7,16,6,16,9]] ∧
    prefixPredecessors [14,12,15,6,3,5,3,0] = [[7,6,7,13,1,2,11,9]] ∧
    prefixPredecessors [14,12,15,6,3,5,12,0] = [] ∧
    prefixPredecessors [14,12,15,6,3,5,12,9] = [[7,6,7,13,1,2,16,4],[7,6,7,13,1,2,16,9]] ∧
    prefixPredecessors [14,12,15,6,3,14,3,0] = [[7,6,7,13,1,7,1,10]] ∧
    prefixPredecessors [14,12,15,6,3,14,12,0] = [[7,6,7,13,1,7,6,0]] ∧
    prefixPredecessors [14,12,15,6,3,14,12,9] = [[7,6,7,13,1,7,6,4]] ∧
    prefixPredecessors [14,12,15,6,12,5,3,0] = [] ∧
    prefixPredecessors [14,12,15,6,12,5,12,0] = [[7,6,7,13,5,12,15,9]] ∧
    prefixPredecessors [14,12,15,6,12,5,12,9] = [[7,6,7,13,5,12,15,14]] ∧
    prefixPredecessors [14,12,15,6,12,14,3,0] = [[7,6,7,13,5,17,1,0]] ∧
    prefixPredecessors [14,12,15,6,12,14,12,0] = [[7,6,7,13,5,17,5,10]] ∧
    prefixPredecessors [14,12,15,6,12,14,12,9] = [[7,6,7,13,5,17,5,9],[7,6,7,13,5,17,5,14]] ∧
    prefixPredecessors [14,12,15,15,3,5,3,0] = [[7,6,7,17,11,2,1,10]] ∧
    prefixPredecessors [14,12,15,15,3,5,12,0] = [[7,6,7,17,11,2,6,0]] ∧
    prefixPredecessors [14,12,15,15,3,5,12,9] = [[7,6,7,17,11,2,6,4]] ∧
    prefixPredecessors [14,12,15,15,3,14,3,0] = [[7,6,7,17,11,6,11,9]] ∧
    prefixPredecessors [14,12,15,15,3,14,12,0] = [] ∧
    prefixPredecessors [14,12,15,15,3,14,12,9] = [[7,6,7,17,11,6,16,4],[7,6,7,17,11,6,16,9]] ∧
    prefixPredecessors [14,12,15,15,12,5,3,0] = [[7,6,7,17,15,12,1,0]] ∧
    prefixPredecessors [14,12,15,15,12,5,12,0] = [[7,6,7,17,15,12,5,10]] ∧
    prefixPredecessors [14,12,15,15,12,5,12,9] = [[7,6,7,17,15,12,5,9],[7,6,7,17,15,12,5,14]] ∧
    prefixPredecessors [14,12,15,15,12,14,3,0] = [] ∧
    prefixPredecessors [14,12,15,15,12,14,12,0] = [[7,6,7,17,15,16,15,9]] ∧
    prefixPredecessors [14,12,15,15,12,14,12,9] = [[7,6,7,17,15,16,15,14]] ∧
    prefixPredecessors [5,8,14,11,14,8,8,3] = [[2,14,6,15,16,13,13,11]] ∧
    prefixPredecessors [2,14,6,15,16,13,13,11] = [[1,7,3,7,18,6,6,15]] := by
  exact ⟨by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows00.rows_15

end Actual196CommonHeadEighteenThirdSavedRows00
