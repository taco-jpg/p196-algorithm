import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows07

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [2,15,18,14,6,15,11,17] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,1,4] = [[5,11,18,9,14,15,10,1]] ∧
    prefixPredecessors [5,11,18,9,14,15,10,1] = [[2,15,18,14,6,17,14,10]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,10] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,1,13] = [[5,11,18,9,14,15,10,6]] ∧
    prefixPredecessors [5,11,18,9,14,15,10,6] = [[2,15,18,14,6,17,14,12]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,12] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,10,4] = [[5,11,18,9,14,15,14,11]] ∧
    prefixPredecessors [5,11,18,9,14,15,14,11] = [[2,15,18,14,6,17,16,15]] ∧
    prefixPredecessors [2,15,18,14,6,17,16,15] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,10,13] = [[5,11,18,9,14,15,14,16]] ∧
    prefixPredecessors [5,11,18,9,14,15,14,16] = [[2,15,18,14,6,17,16,17]] ∧
    prefixPredecessors [2,15,18,14,6,17,16,17] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,1,4] = [[5,11,18,14,4,11,10,1]] ∧
    prefixPredecessors [5,11,18,14,4,11,10,1] = [[2,15,18,16,11,15,4,10]] ∧
    prefixPredecessors [2,15,18,16,11,15,4,10] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,1,13] = [[5,11,18,14,4,11,10,6]] ∧
    prefixPredecessors [5,11,18,14,4,11,10,6] = [[2,15,18,16,11,15,4,13]] ∧
    prefixPredecessors [2,15,18,16,11,15,4,13] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,10,4] = [[5,11,18,14,4,11,14,11]] ∧
    prefixPredecessors [5,11,18,14,4,11,14,11] = [[2,15,18,16,11,15,6,15]] ∧
    prefixPredecessors [2,15,18,16,11,15,6,15] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,10,13] = [[5,11,18,14,4,11,14,16]] ∧
    prefixPredecessors [5,11,18,14,4,11,14,16] = [[2,15,18,16,11,15,6,18]] ∧
    prefixPredecessors [2,15,18,16,11,15,6,18] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,1,4] = [[5,11,18,14,4,16,0,2]] ∧
    prefixPredecessors [5,11,18,14,4,16,0,2] = [[2,15,18,16,11,17,9,10]] ∧
    prefixPredecessors [2,15,18,16,11,17,9,10] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,1,13] = [[5,11,18,14,4,16,0,6]] ∧
    prefixPredecessors [5,11,18,14,4,16,0,6] = [[2,15,18,16,11,17,9,12]] ∧
    prefixPredecessors [2,15,18,16,11,17,9,12] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,10,4] = [[5,11,18,14,4,16,4,12]] := by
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
    prefixPredecessors [5,11,18,14,4,16,4,12] = [[2,15,18,16,11,17,11,15]] ∧
    prefixPredecessors [2,15,18,16,11,17,11,15] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,10,13] = [[5,11,18,14,4,16,4,16]] ∧
    prefixPredecessors [5,11,18,14,4,16,4,16] = [[2,15,18,16,11,17,11,17]] ∧
    prefixPredecessors [2,15,18,16,11,17,11,17] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,1,4] = [[5,16,8,10,0,1,10,11]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,11] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,1,13] = [[5,16,8,10,0,1,10,16]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,16] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,10,4] = [[5,16,8,10,0,1,15,1]] ∧
    prefixPredecessors [5,16,8,10,0,1,15,1] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,10,13] = [[5,16,8,10,0,1,15,6]] ∧
    prefixPredecessors [5,16,8,10,0,1,15,6] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,1,4] = [[5,16,8,10,0,6,0,12]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,12] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,1,13] = [[5,16,8,10,0,6,0,16]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,16] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,10,4] = [[5,16,8,10,0,6,5,2]] ∧
    prefixPredecessors [5,16,8,10,0,6,5,2] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,10,13] = [[5,16,8,10,0,6,5,6]] ∧
    prefixPredecessors [5,16,8,10,0,6,5,6] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,1,4] = [[5,16,8,10,4,11,10,1]] ∧
    prefixPredecessors [5,16,8,10,4,11,10,1] = [[2,18,3,15,1,15,14,10]] ∧
    prefixPredecessors [2,18,3,15,1,15,14,10] = [[1,9,1,17,10,7,7,5]] ∧
    prefixPredecessors [1,9,1,17,10,7,7,5] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,1,13] = [[5,16,8,10,4,11,10,6]] ∧
    prefixPredecessors [5,16,8,10,4,11,10,6] = [[2,18,3,15,1,15,14,12]] ∧
    prefixPredecessors [2,18,3,15,1,15,14,12] = [[1,9,1,17,10,7,7,6]] ∧
    prefixPredecessors [1,9,1,17,10,7,7,6] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,10,4] = [[5,16,8,10,4,11,14,11]] ∧
    prefixPredecessors [5,16,8,10,4,11,14,11] = [[2,18,3,15,1,15,16,15]] ∧
    prefixPredecessors [2,18,3,15,1,15,16,15] = [[1,9,1,17,10,7,8,7]] := by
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
    prefixPredecessors [1,9,1,17,10,7,8,7] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,10,13] = [[5,16,8,10,4,11,14,16]] ∧
    prefixPredecessors [5,16,8,10,4,11,14,16] = [[2,18,3,15,1,15,16,17]] ∧
    prefixPredecessors [2,18,3,15,1,15,16,17] = [[1,9,1,17,10,7,8,8]] ∧
    prefixPredecessors [1,9,1,17,10,7,8,8] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,1,4] = [[5,16,8,10,4,16,0,2]] ∧
    prefixPredecessors [5,16,8,10,4,16,0,2] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,1,13] = [[5,16,8,10,4,16,0,6]] ∧
    prefixPredecessors [5,16,8,10,4,16,0,6] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,10,4] = [[5,16,8,10,4,16,4,12]] ∧
    prefixPredecessors [5,16,8,10,4,16,4,12] = [[2,18,3,15,1,18,1,16]] ∧
    prefixPredecessors [2,18,3,15,1,18,1,16] = [[1,9,1,17,10,8,10,17]] ∧
    prefixPredecessors [1,9,1,17,10,8,10,17] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,10,13] = [[5,16,8,10,4,16,4,16]] ∧
    prefixPredecessors [5,16,8,10,4,16,4,16] = [[2,18,3,15,1,18,1,18]] ∧
    prefixPredecessors [2,18,3,15,1,18,1,18] = [[1,9,1,17,10,8,10,18]] ∧
    prefixPredecessors [1,9,1,17,10,8,10,18] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,1,4] = [[5,16,8,9,15,1,0,12],[5,16,8,14,14,11,0,2]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,12] = [[2,18,3,14,17,0,0,6]] ∧
    prefixPredecessors [2,18,3,14,17,0,0,6] = [[1,9,1,17,8,0,0,3]] ∧
    prefixPredecessors [1,9,1,17,8,0,0,3] = [] ∧
    prefixPredecessors [5,16,8,14,14,11,0,2] = [[2,18,3,17,6,15,9,10]] ∧
    prefixPredecessors [2,18,3,17,6,15,9,10] = [[1,9,1,18,12,17,4,5],[1,9,1,18,12,17,9,4]] ∧
    prefixPredecessors [1,9,1,18,12,17,4,5] = [] ∧
    prefixPredecessors [1,9,1,18,12,17,9,4] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,1,13] = [[5,16,8,9,15,1,0,16],[5,16,8,14,14,11,0,6]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,16] = [[2,18,3,14,17,0,0,8]] ∧
    prefixPredecessors [2,18,3,14,17,0,0,8] = [[1,9,1,17,8,0,0,4]] ∧
    prefixPredecessors [1,9,1,17,8,0,0,4] = [] ∧
    prefixPredecessors [5,16,8,14,14,11,0,6] = [[2,18,3,17,6,15,9,12]] ∧
    prefixPredecessors [2,18,3,17,6,15,9,12] = [[1,9,1,18,12,17,4,6],[1,9,1,18,12,17,9,5]] ∧
    prefixPredecessors [1,9,1,18,12,17,4,6] = [] := by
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
    prefixPredecessors [1,9,1,18,12,17,9,5] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,10,4] = [[5,16,8,9,15,1,5,2],[5,16,8,14,14,11,4,12]] ∧
    prefixPredecessors [5,16,8,9,15,1,5,2] = [[2,18,3,9,17,10,2,1],[2,18,3,14,17,0,2,11]] ∧
    prefixPredecessors [2,18,3,9,17,10,2,1] = [[1,9,1,9,18,14,10,10],[1,9,1,14,18,4,11,0]] ∧
    prefixPredecessors [1,9,1,9,18,14,10,10] = [] ∧
    prefixPredecessors [1,9,1,14,18,4,11,0] = [] ∧
    prefixPredecessors [2,18,3,14,17,0,2,11] = [[1,9,1,17,8,0,1,5]] ∧
    prefixPredecessors [1,9,1,17,8,0,1,5] = [] ∧
    prefixPredecessors [5,16,8,14,14,11,4,12] = [[2,18,3,17,6,15,11,15]] ∧
    prefixPredecessors [2,18,3,17,6,15,11,15] = [[1,9,1,18,12,17,5,7]] ∧
    prefixPredecessors [1,9,1,18,12,17,5,7] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,10,13] = [[5,16,8,9,15,1,5,6],[5,16,8,14,14,11,4,16]] ∧
    prefixPredecessors [5,16,8,9,15,1,5,6] = [[2,18,3,9,17,10,2,3],[2,18,3,14,17,0,2,13]] ∧
    prefixPredecessors [2,18,3,9,17,10,2,3] = [[1,9,1,9,18,14,10,11],[1,9,1,14,18,4,11,1]] ∧
    prefixPredecessors [1,9,1,9,18,14,10,11] = [] ∧
    prefixPredecessors [1,9,1,14,18,4,11,1] = [] ∧
    prefixPredecessors [2,18,3,14,17,0,2,13] = [[1,9,1,17,8,0,1,6]] ∧
    prefixPredecessors [1,9,1,17,8,0,1,6] = [] ∧
    prefixPredecessors [5,16,8,14,14,11,4,16] = [[2,18,3,17,6,15,11,17]] ∧
    prefixPredecessors [2,18,3,17,6,15,11,17] = [[1,9,1,18,12,17,5,8]] ∧
    prefixPredecessors [1,9,1,18,12,17,5,8] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,1,4] = [[5,16,8,9,15,5,10,11],[5,16,8,14,14,15,10,1]] ∧
    prefixPredecessors [5,16,8,9,15,5,10,11] = [[2,18,3,9,17,12,4,15],[2,18,3,14,17,2,5,5]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,15] = [[1,9,1,9,18,15,11,17],[1,9,1,14,18,5,12,7]] ∧
    prefixPredecessors [1,9,1,9,18,15,11,17] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,12,7] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,5,5] = [[1,9,1,17,8,1,2,12]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,12] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,10,1] = [[2,18,3,17,6,17,14,10]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,10] = [[1,9,1,18,12,18,6,15]] ∧
    prefixPredecessors [1,9,1,18,12,18,6,15] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,1,13] = [[5,16,8,9,15,5,10,16],[5,16,8,14,14,15,10,6]] := by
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
    prefixPredecessors [5,16,8,9,15,5,10,16] = [[2,18,3,9,17,12,4,18],[2,18,3,14,17,2,5,8]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,18] = [[1,9,1,9,18,15,11,18],[1,9,1,14,18,5,12,8]] ∧
    prefixPredecessors [1,9,1,9,18,15,11,18] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,12,8] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,5,8] = [[1,9,1,17,8,1,2,14]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,14] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,10,6] = [[2,18,3,17,6,17,14,12]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,12] = [[1,9,1,18,12,18,6,16]] ∧
    prefixPredecessors [1,9,1,18,12,18,6,16] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,10,4] = [[5,16,8,9,15,5,15,1],[5,16,8,14,14,15,14,11]] ∧
    prefixPredecessors [5,16,8,9,15,5,15,1] = [[2,18,3,9,17,12,7,0],[2,18,3,14,17,2,7,10]] ∧
    prefixPredecessors [2,18,3,9,17,12,7,0] = [[1,9,1,14,18,5,13,9]] ∧
    prefixPredecessors [1,9,1,14,18,5,13,9] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,7,10] = [[1,9,1,17,8,1,3,15]] ∧
    prefixPredecessors [1,9,1,17,8,1,3,15] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,14,11] = [[2,18,3,17,6,17,16,15]] ∧
    prefixPredecessors [2,18,3,17,6,17,16,15] = [[1,9,1,18,12,18,7,17]] ∧
    prefixPredecessors [1,9,1,18,12,18,7,17] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,10,13] = [[5,16,8,9,15,5,15,6],[5,16,8,14,14,15,14,16]] ∧
    prefixPredecessors [5,16,8,9,15,5,15,6] = [[2,18,3,9,17,12,7,3],[2,18,3,14,17,2,7,13]] ∧
    prefixPredecessors [2,18,3,9,17,12,7,3] = [[1,9,1,9,18,15,13,1],[1,9,1,14,18,5,13,11]] ∧
    prefixPredecessors [1,9,1,9,18,15,13,1] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,13,11] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,7,13] = [[1,9,1,17,8,1,3,16]] ∧
    prefixPredecessors [1,9,1,17,8,1,3,16] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,14,16] = [[2,18,3,17,6,17,16,17]] ∧
    prefixPredecessors [2,18,3,17,6,17,16,17] = [[1,9,1,18,12,18,7,18]] ∧
    prefixPredecessors [1,9,1,18,12,18,7,18] = [] ∧
    prefixPredecessors [4,11,9,8,13,7,18,9] = [[2,5,14,13,16,3,9,4]] ∧
    prefixPredecessors [2,5,14,13,16,3,9,4] = [[1,2,17,6,8,1,9,12],[1,2,17,6,8,1,14,11]] ∧
    prefixPredecessors [1,2,17,6,8,1,9,12] = [] ∧
    prefixPredecessors [1,2,17,6,8,1,14,11] = [] := by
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
    prefixPredecessors [9,2,14,17,16,16,7,1] = [[4,11,6,18,17,17,13,0]] ∧
    prefixPredecessors [4,11,6,18,17,17,13,0] = [[2,5,13,8,18,18,6,0]] ∧
    prefixPredecessors [2,5,13,8,18,18,6,0] = [[1,2,16,13,18,18,12,9]] ∧
    prefixPredecessors [1,2,16,13,18,18,12,9] = [] ∧
    prefixPredecessors [18,5,9,16,14,13,15,11] = [[9,2,9,18,6,16,17,5],[9,2,14,17,16,16,7,5]] ∧
    prefixPredecessors [9,2,9,18,6,16,17,5] = [[4,11,4,9,3,8,8,12],[4,11,9,8,13,7,18,12]] ∧
    prefixPredecessors [4,11,4,9,3,8,8,12] = [[2,5,12,4,1,14,3,16],[2,5,12,9,1,4,4,6]] ∧
    prefixPredecessors [2,5,12,4,1,14,3,16] = [[1,2,16,1,10,16,11,7]] ∧
    prefixPredecessors [2,5,12,9,1,4,4,6] = [[1,2,16,4,0,12,1,13],[1,2,16,9,0,2,2,3],[11,3,9,0,1,3,1,5],[11,3,9,0,1,3,1,14],[11,3,9,0,1,3,10,5],[11,3,9,0,1,3,10,14],[11,3,9,0,1,12,1,5],[11,3,9,0,1,12,1,14],[11,3,9,0,1,12,10,5],[11,3,9,0,1,12,10,14],[11,3,9,0,10,3,1,5],[11,3,9,0,10,3,1,14],[11,3,9,0,10,3,10,5],[11,3,9,0,10,3,10,14],[11,3,9,0,10,12,1,5],[11,3,9,0,10,12,1,14],[11,3,9,0,10,12,10,5],[11,3,9,0,10,12,10,14],[11,3,18,0,1,3,1,5],[11,3,18,0,1,3,1,14],[11,3,18,0,1,3,10,5],[11,3,18,0,1,3,10,14],[11,3,18,0,1,12,1,5],[11,3,18,0,1,12,1,14],[11,3,18,0,1,12,10,5],[11,3,18,0,1,12,10,14],[11,3,18,0,10,3,1,5],[11,3,18,0,10,3,1,14],[11,3,18,0,10,3,10,5],[11,3,18,0,10,3,10,14],[11,3,18,0,10,12,1,5],[11,3,18,0,10,12,1,14],[11,3,18,0,10,12,10,5],[11,3,18,0,10,12,10,14],[11,3,18,9,10,3,1,5],[11,3,18,9,10,3,1,14],[11,3,18,9,10,3,10,5],[11,3,18,9,10,3,10,14],[11,3,18,9,10,12,1,5],[11,3,18,9,10,12,1,14],[11,3,18,9,10,12,10,5],[11,3,18,9,10,12,10,14],[11,12,18,0,1,3,1,5],[11,12,18,0,1,3,1,14],[11,12,18,0,1,3,10,5],[11,12,18,0,1,3,10,14],[11,12,18,0,1,12,1,5],[11,12,18,0,1,12,1,14],[11,12,18,0,1,12,10,5],[11,12,18,0,1,12,10,14],[11,12,18,0,10,3,1,5],[11,12,18,0,10,3,1,14],[11,12,18,0,10,3,10,5],[11,12,18,0,10,3,10,14],[11,12,18,0,10,12,1,5],[11,12,18,0,10,12,1,14],[11,12,18,0,10,12,10,5],[11,12,18,0,10,12,10,14],[11,12,18,9,10,3,1,5],[11,12,18,9,10,3,1,14],[11,12,18,9,10,3,10,5],[11,12,18,9,10,3,10,14],[11,12,18,9,10,12,1,5],[11,12,18,9,10,12,1,14],[11,12,18,9,10,12,10,5],[11,12,18,9,10,12,10,14]] ∧
    prefixPredecessors [1,2,16,4,0,12,1,13] = [] ∧
    prefixPredecessors [1,2,16,9,0,2,2,3] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,1,5] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,1,14] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,10,5] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,10,14] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,1,5] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,1,14] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,10,5] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,10,14] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,1,5] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,1,14] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,10,5] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,10,14] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,1,5] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,1,14] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,10,5] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,10,14] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,1,5] = [[5,11,18,9,10,1,0,12]] ∧
    prefixPredecessors [11,3,18,0,1,3,1,14] = [[5,11,18,9,10,1,0,17]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,17] = [[2,15,18,14,4,10,9,18]] ∧
    prefixPredecessors [2,15,18,14,4,10,9,18] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,10,5] = [[5,11,18,9,10,1,5,2]] := by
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
    prefixPredecessors [11,3,18,0,1,3,10,14] = [[5,11,18,9,10,1,5,7]] ∧
    prefixPredecessors [5,11,18,9,10,1,5,7] = [[2,15,18,14,4,10,12,3]] ∧
    prefixPredecessors [2,15,18,14,4,10,12,3] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,1,5] = [[5,11,18,9,10,5,10,12]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,12] = [[2,15,18,14,4,12,14,15]] ∧
    prefixPredecessors [11,3,18,0,1,12,1,14] = [[5,11,18,9,10,5,10,16]] ∧
    prefixPredecessors [11,3,18,0,1,12,10,5] = [[5,11,18,9,10,5,15,2]] ∧
    prefixPredecessors [5,11,18,9,10,5,15,2] = [[2,15,18,14,4,12,17,0]] ∧
    prefixPredecessors [11,3,18,0,1,12,10,14] = [[5,11,18,9,10,5,15,6]] ∧
    prefixPredecessors [11,3,18,0,10,3,1,5] = [[5,11,18,9,14,11,0,2]] ∧
    prefixPredecessors [11,3,18,0,10,3,1,14] = [[5,11,18,9,14,11,0,7]] ∧
    prefixPredecessors [5,11,18,9,14,11,0,7] = [[2,15,18,14,6,15,9,13]] ∧
    prefixPredecessors [2,15,18,14,6,15,9,13] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,10,5] = [[5,11,18,9,14,11,4,12]] ∧
    prefixPredecessors [11,3,18,0,10,3,10,14] = [[5,11,18,9,14,11,4,17]] ∧
    prefixPredecessors [5,11,18,9,14,11,4,17] = [[2,15,18,14,6,15,11,18]] ∧
    prefixPredecessors [2,15,18,14,6,15,11,18] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,1,5] = [[5,11,18,9,14,15,10,2]] ∧
    prefixPredecessors [5,11,18,9,14,15,10,2] = [[2,15,18,14,6,17,14,10]] ∧
    prefixPredecessors [11,3,18,0,10,12,1,14] = [[5,11,18,9,14,15,10,6]] ∧
    prefixPredecessors [11,3,18,0,10,12,10,5] = [[5,11,18,9,14,15,14,12]] ∧
    prefixPredecessors [5,11,18,9,14,15,14,12] = [[2,15,18,14,6,17,16,15]] ∧
    prefixPredecessors [11,3,18,0,10,12,10,14] = [[5,11,18,9,14,15,14,16]] ∧
    prefixPredecessors [11,3,18,9,10,3,1,5] = [[5,11,18,14,4,11,10,2]] ∧
    prefixPredecessors [5,11,18,14,4,11,10,2] = [[2,15,18,16,11,15,4,11]] ∧
    prefixPredecessors [2,15,18,16,11,15,4,11] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,1,14] = [[5,11,18,14,4,11,10,6]] ∧
    prefixPredecessors [11,3,18,9,10,3,10,5] = [[5,11,18,14,4,11,14,12]] ∧
    prefixPredecessors [5,11,18,14,4,11,14,12] = [[2,15,18,16,11,15,6,16]] ∧
    prefixPredecessors [2,15,18,16,11,15,6,16] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,10,14] = [[5,11,18,14,4,11,14,16]] ∧
    prefixPredecessors [11,3,18,9,10,12,1,5] = [[5,11,18,14,4,16,0,2]] := by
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
    prefixPredecessors [11,3,18,9,10,12,1,14] = [[5,11,18,14,4,16,0,7]] ∧
    prefixPredecessors [5,11,18,14,4,16,0,7] = [[2,15,18,16,11,17,9,13]] ∧
    prefixPredecessors [2,15,18,16,11,17,9,13] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,10,5] = [[5,11,18,14,4,16,4,12]] ∧
    prefixPredecessors [11,3,18,9,10,12,10,14] = [[5,11,18,14,4,16,4,17]] ∧
    prefixPredecessors [5,11,18,14,4,16,4,17] = [[2,15,18,16,11,17,11,18]] ∧
    prefixPredecessors [2,15,18,16,11,17,11,18] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,1,5] = [[5,16,8,10,0,1,10,12]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,12] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,1,14] = [[5,16,8,10,0,1,10,16]] ∧
    prefixPredecessors [11,12,18,0,1,3,10,5] = [[5,16,8,10,0,1,15,2]] ∧
    prefixPredecessors [5,16,8,10,0,1,15,2] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,10,14] = [[5,16,8,10,0,1,15,6]] ∧
    prefixPredecessors [11,12,18,0,1,12,1,5] = [[5,16,8,10,0,6,0,12]] ∧
    prefixPredecessors [11,12,18,0,1,12,1,14] = [[5,16,8,10,0,6,0,17]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,17] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,10,5] = [[5,16,8,10,0,6,5,2]] ∧
    prefixPredecessors [11,12,18,0,1,12,10,14] = [[5,16,8,10,0,6,5,7]] ∧
    prefixPredecessors [5,16,8,10,0,6,5,7] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,1,5] = [[5,16,8,10,4,11,10,2]] ∧
    prefixPredecessors [5,16,8,10,4,11,10,2] = [[2,18,3,15,1,15,14,10]] ∧
    prefixPredecessors [11,12,18,0,10,3,1,14] = [[5,16,8,10,4,11,10,6]] ∧
    prefixPredecessors [11,12,18,0,10,3,10,5] = [[5,16,8,10,4,11,14,12]] ∧
    prefixPredecessors [5,16,8,10,4,11,14,12] = [[2,18,3,15,1,15,16,15]] ∧
    prefixPredecessors [11,12,18,0,10,3,10,14] = [[5,16,8,10,4,11,14,16]] ∧
    prefixPredecessors [11,12,18,0,10,12,1,5] = [[5,16,8,10,4,16,0,2]] ∧
    prefixPredecessors [11,12,18,0,10,12,1,14] = [[5,16,8,10,4,16,0,7]] ∧
    prefixPredecessors [5,16,8,10,4,16,0,7] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,10,5] = [[5,16,8,10,4,16,4,12]] ∧
    prefixPredecessors [11,12,18,0,10,12,10,14] = [[5,16,8,10,4,16,4,17]] ∧
    prefixPredecessors [5,16,8,10,4,16,4,17] = [[2,18,3,15,1,18,1,18]] ∧
    prefixPredecessors [11,12,18,9,10,3,1,5] = [[5,16,8,9,15,1,0,12],[5,16,8,14,14,11,0,2]] := by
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
    prefixPredecessors [11,12,18,9,10,3,1,14] = [[5,16,8,9,15,1,0,17],[5,16,8,14,14,11,0,7]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,17] = [[2,18,3,14,17,0,0,8]] ∧
    prefixPredecessors [5,16,8,14,14,11,0,7] = [[2,18,3,17,6,15,9,13]] ∧
    prefixPredecessors [2,18,3,17,6,15,9,13] = [[1,9,1,18,12,17,4,6],[1,9,1,18,12,17,9,6]] ∧
    prefixPredecessors [1,9,1,18,12,17,9,6] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,10,5] = [[5,16,8,9,15,1,5,2],[5,16,8,14,14,11,4,12]] ∧
    prefixPredecessors [11,12,18,9,10,3,10,14] = [[5,16,8,9,15,1,5,7],[5,16,8,14,14,11,4,17]] ∧
    prefixPredecessors [5,16,8,9,15,1,5,7] = [[2,18,3,9,17,10,2,3],[2,18,3,14,17,0,2,13]] ∧
    prefixPredecessors [5,16,8,14,14,11,4,17] = [[2,18,3,17,6,15,11,18]] ∧
    prefixPredecessors [2,18,3,17,6,15,11,18] = [[1,9,1,18,12,17,5,9]] ∧
    prefixPredecessors [1,9,1,18,12,17,5,9] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,1,5] = [[5,16,8,9,15,5,10,12],[5,16,8,14,14,15,10,2]] ∧
    prefixPredecessors [5,16,8,9,15,5,10,12] = [[2,18,3,9,17,12,4,16],[2,18,3,14,17,2,5,6]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,16] = [[1,9,1,9,18,15,11,17],[1,9,1,14,18,5,12,7]] ∧
    prefixPredecessors [2,18,3,14,17,2,5,6] = [[1,9,1,17,8,1,2,13]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,13] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,10,2] = [[2,18,3,17,6,17,14,10]] ∧
    prefixPredecessors [11,12,18,9,10,12,1,14] = [[5,16,8,9,15,5,10,16],[5,16,8,14,14,15,10,6]] ∧
    prefixPredecessors [11,12,18,9,10,12,10,5] = [[5,16,8,9,15,5,15,2],[5,16,8,14,14,15,14,12]] ∧
    prefixPredecessors [5,16,8,9,15,5,15,2] = [[2,18,3,9,17,12,7,1],[2,18,3,14,17,2,7,11]] ∧
    prefixPredecessors [2,18,3,9,17,12,7,1] = [[1,9,1,9,18,15,13,0],[1,9,1,14,18,5,13,10]] ∧
    prefixPredecessors [1,9,1,9,18,15,13,0] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,13,10] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,7,11] = [[1,9,1,17,8,1,3,15]] ∧
    prefixPredecessors [5,16,8,14,14,15,14,12] = [[2,18,3,17,6,17,16,15]] ∧
    prefixPredecessors [11,12,18,9,10,12,10,14] = [[5,16,8,9,15,5,15,6],[5,16,8,14,14,15,14,16]] ∧
    prefixPredecessors [4,11,9,8,13,7,18,12] = [[2,5,14,13,16,3,9,6]] ∧
    prefixPredecessors [2,5,14,13,16,3,9,6] = [[1,2,17,6,8,1,9,13],[1,2,17,6,8,1,14,12]] ∧
    prefixPredecessors [1,2,17,6,8,1,9,13] = [] ∧
    prefixPredecessors [1,2,17,6,8,1,14,12] = [] ∧
    prefixPredecessors [9,2,14,17,16,16,7,5] = [[4,11,6,18,17,17,13,2]] ∧
    prefixPredecessors [4,11,6,18,17,17,13,2] = [[2,5,13,8,18,18,6,1]] := by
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
    prefixPredecessors [2,5,13,8,18,18,6,1] = [[1,2,16,13,18,18,12,10]] ∧
    prefixPredecessors [1,2,16,13,18,18,12,10] = [] ∧
    prefixPredecessors [9,14,15,6,12,9,10,17] = [[4,17,7,3,6,4,15,8]] ∧
    prefixPredecessors [4,17,7,3,6,4,15,8] = [[2,8,13,11,2,12,7,4]] ∧
    prefixPredecessors [2,8,13,11,2,12,7,4] = [[1,4,6,15,10,15,13,1]] ∧
    prefixPredecessors [1,4,6,15,10,15,13,1] = [] ∧
    prefixPredecessors [9,14,15,15,3,0,1,8] = [[4,17,7,7,11,9,10,3]] ∧
    prefixPredecessors [4,17,7,7,11,9,10,3] = [[2,8,13,13,5,4,15,1]] ∧
    prefixPredecessors [2,8,13,13,5,4,15,1] = [[1,4,6,16,12,1,17,10]] ∧
    prefixPredecessors [1,4,6,16,12,1,17,10] = [] ∧
    prefixPredecessors [9,14,15,15,3,0,1,17] = [[4,17,7,7,11,9,10,8]] ∧
    prefixPredecessors [4,17,7,7,11,9,10,8] = [[2,8,13,13,5,4,15,3]] ∧
    prefixPredecessors [2,8,13,13,5,4,15,3] = [[1,4,6,16,12,1,17,11]] ∧
    prefixPredecessors [1,4,6,16,12,1,17,11] = [] ∧
    prefixPredecessors [9,14,15,15,3,0,10,8] = [[4,17,7,7,11,9,14,13]] ∧
    prefixPredecessors [4,17,7,7,11,9,14,13] = [[2,8,13,13,5,4,17,6]] ∧
    prefixPredecessors [2,8,13,13,5,4,17,6] = [[1,4,6,16,12,1,18,12]] ∧
    prefixPredecessors [1,4,6,16,12,1,18,12] = [] ∧
    prefixPredecessors [9,14,15,15,3,0,10,17] = [[4,17,7,7,11,9,14,18]] ∧
    prefixPredecessors [4,17,7,7,11,9,14,18] = [[2,8,13,13,5,4,17,8]] ∧
    prefixPredecessors [2,8,13,13,5,4,17,8] = [[1,4,6,16,12,1,18,13]] ∧
    prefixPredecessors [1,4,6,16,12,1,18,13] = [] ∧
    prefixPredecessors [9,14,15,15,12,0,1,8] = [] ∧
    prefixPredecessors [9,14,15,15,12,0,1,17] = [] ∧
    prefixPredecessors [9,14,15,15,12,0,10,8] = [] ∧
    prefixPredecessors [9,14,15,15,12,0,10,17] = [] ∧
    prefixPredecessors [9,14,15,15,12,9,10,8] = [[4,17,7,7,16,4,5,4],[4,17,7,7,16,9,4,14]] ∧
    prefixPredecessors [4,17,7,7,16,4,5,4] = [[2,8,13,13,7,12,2,2]] ∧
    prefixPredecessors [2,8,13,13,7,12,2,2] = [[1,4,6,16,13,5,11,0]] ∧
    prefixPredecessors [1,4,6,16,13,5,11,0] = [] ∧
    prefixPredecessors [4,17,7,7,16,9,4,14] = [[2,8,13,13,7,9,12,6],[2,8,13,13,7,14,11,16]] ∧
    prefixPredecessors [2,8,13,13,7,9,12,6] = [[1,4,6,16,13,4,6,3],[1,4,6,16,13,9,5,13],[11,6,7,6,1,8,4,2],[11,6,7,6,1,8,4,11],[11,6,7,6,1,8,13,2],[11,6,7,6,1,8,13,11],[11,6,7,6,1,17,4,2],[11,6,7,6,1,17,4,11],[11,6,7,6,1,17,13,2],[11,6,7,6,1,17,13,11],[11,6,7,6,10,8,4,2],[11,6,7,6,10,8,4,11],[11,6,7,6,10,8,13,2],[11,6,7,6,10,8,13,11],[11,6,7,6,10,17,4,2],[11,6,7,6,10,17,4,11],[11,6,7,6,10,17,13,2],[11,6,7,6,10,17,13,11],[11,6,7,15,1,8,4,2],[11,6,7,15,1,8,4,11],[11,6,7,15,1,8,13,2],[11,6,7,15,1,8,13,11],[11,6,7,15,1,17,4,2],[11,6,7,15,1,17,4,11],[11,6,7,15,1,17,13,2],[11,6,7,15,1,17,13,11],[11,6,7,15,10,8,4,2],[11,6,7,15,10,8,4,11],[11,6,7,15,10,8,13,2],[11,6,7,15,10,8,13,11],[11,6,7,15,10,17,4,2],[11,6,7,15,10,17,4,11],[11,6,7,15,10,17,13,2],[11,6,7,15,10,17,13,11],[11,6,16,6,1,8,4,2],[11,6,16,6,1,8,4,11],[11,6,16,6,1,8,13,2],[11,6,16,6,1,8,13,11],[11,6,16,6,1,17,4,2],[11,6,16,6,1,17,4,11],[11,6,16,6,1,17,13,2],[11,6,16,6,1,17,13,11],[11,6,16,6,10,8,4,2],[11,6,16,6,10,8,4,11],[11,6,16,6,10,8,13,2],[11,6,16,6,10,8,13,11],[11,6,16,6,10,17,4,2],[11,6,16,6,10,17,4,11],[11,6,16,6,10,17,13,2],[11,6,16,6,10,17,13,11],[11,6,16,15,1,8,4,2],[11,6,16,15,1,8,4,11],[11,6,16,15,1,8,13,2],[11,6,16,15,1,8,13,11],[11,6,16,15,1,17,4,2],[11,6,16,15,1,17,4,11],[11,6,16,15,1,17,13,2],[11,6,16,15,1,17,13,11],[11,6,16,15,10,8,4,2],[11,6,16,15,10,8,4,11],[11,6,16,15,10,8,13,2],[11,6,16,15,10,8,13,11],[11,6,16,15,10,17,4,2],[11,6,16,15,10,17,4,11],[11,6,16,15,10,17,13,2],[11,6,16,15,10,17,13,11],[11,15,7,6,1,8,4,2],[11,15,7,6,1,8,4,11],[11,15,7,6,1,8,13,2],[11,15,7,6,1,8,13,11],[11,15,7,6,1,17,4,2],[11,15,7,6,1,17,4,11],[11,15,7,6,1,17,13,2],[11,15,7,6,1,17,13,11],[11,15,7,6,10,8,4,2],[11,15,7,6,10,8,4,11],[11,15,7,6,10,8,13,2],[11,15,7,6,10,8,13,11],[11,15,7,6,10,17,4,2],[11,15,7,6,10,17,4,11],[11,15,7,6,10,17,13,2],[11,15,7,6,10,17,13,11],[11,15,7,15,1,8,4,2],[11,15,7,15,1,8,4,11],[11,15,7,15,1,8,13,2],[11,15,7,15,1,8,13,11],[11,15,7,15,1,17,4,2],[11,15,7,15,1,17,4,11],[11,15,7,15,1,17,13,2],[11,15,7,15,1,17,13,11],[11,15,7,15,10,8,4,2],[11,15,7,15,10,8,4,11],[11,15,7,15,10,8,13,2],[11,15,7,15,10,8,13,11],[11,15,7,15,10,17,4,2],[11,15,7,15,10,17,4,11],[11,15,7,15,10,17,13,2],[11,15,7,15,10,17,13,11],[11,15,16,6,1,8,4,2],[11,15,16,6,1,8,4,11],[11,15,16,6,1,8,13,2],[11,15,16,6,1,8,13,11],[11,15,16,6,1,17,4,2],[11,15,16,6,1,17,4,11],[11,15,16,6,1,17,13,2],[11,15,16,6,1,17,13,11],[11,15,16,6,10,8,4,2],[11,15,16,6,10,8,4,11],[11,15,16,6,10,8,13,2],[11,15,16,6,10,8,13,11],[11,15,16,6,10,17,4,2],[11,15,16,6,10,17,4,11],[11,15,16,6,10,17,13,2],[11,15,16,6,10,17,13,11],[11,15,16,15,1,8,4,2],[11,15,16,15,1,8,4,11],[11,15,16,15,1,8,13,2],[11,15,16,15,1,8,13,11],[11,15,16,15,1,17,4,2],[11,15,16,15,1,17,4,11],[11,15,16,15,1,17,13,2],[11,15,16,15,1,17,13,11],[11,15,16,15,10,8,4,2],[11,15,16,15,10,8,4,11],[11,15,16,15,10,8,13,2],[11,15,16,15,10,8,13,11],[11,15,16,15,10,17,4,2],[11,15,16,15,10,17,4,11],[11,15,16,15,10,17,13,2],[11,15,16,15,10,17,13,11]] := by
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
    prefixPredecessors [1,4,6,16,13,4,6,3] = [] ∧
    prefixPredecessors [1,4,6,16,13,9,5,13] = [] ∧
    prefixPredecessors [11,6,7,6,1,8,4,2] = [[5,13,3,3,0,14,1,11]] ∧
    prefixPredecessors [5,13,3,3,0,14,1,11] = [[2,16,11,1,0,7,0,15]] ∧
    prefixPredecessors [2,16,11,1,0,7,0,15] = [] ∧
    prefixPredecessors [11,6,7,6,1,8,4,11] = [[5,13,3,3,0,14,1,15]] ∧
    prefixPredecessors [5,13,3,3,0,14,1,15] = [[2,16,11,1,0,7,0,17]] ∧
    prefixPredecessors [2,16,11,1,0,7,0,17] = [] ∧
    prefixPredecessors [11,6,7,6,1,8,13,2] = [[5,13,3,3,0,14,6,1]] ∧
    prefixPredecessors [5,13,3,3,0,14,6,1] = [[2,16,11,1,0,7,3,0]] ∧
    prefixPredecessors [2,16,11,1,0,7,3,0] = [[1,8,5,10,9,13,1,0]] ∧
    prefixPredecessors [1,8,5,10,9,13,1,0] = [] ∧
    prefixPredecessors [11,6,7,6,1,8,13,11] = [[5,13,3,3,0,14,6,5]] ∧
    prefixPredecessors [5,13,3,3,0,14,6,5] = [[2,16,11,1,0,7,3,2]] ∧
    prefixPredecessors [2,16,11,1,0,7,3,2] = [[1,8,5,10,9,13,1,1]] ∧
    prefixPredecessors [1,8,5,10,9,13,1,1] = [] ∧
    prefixPredecessors [11,6,7,6,1,17,4,2] = [[5,13,3,3,0,18,11,10]] ∧
    prefixPredecessors [5,13,3,3,0,18,11,10] = [[2,16,11,1,0,9,5,15]] ∧
    prefixPredecessors [2,16,11,1,0,9,5,15] = [[1,8,5,10,9,14,2,7]] ∧
    prefixPredecessors [1,8,5,10,9,14,2,7] = [] ∧
    prefixPredecessors [11,6,7,6,1,17,4,11] = [[5,13,3,3,0,18,11,15]] ∧
    prefixPredecessors [5,13,3,3,0,18,11,15] = [[2,16,11,1,0,9,5,17]] ∧
    prefixPredecessors [2,16,11,1,0,9,5,17] = [[1,8,5,10,9,14,2,8]] ∧
    prefixPredecessors [1,8,5,10,9,14,2,8] = [] ∧
    prefixPredecessors [11,6,7,6,1,17,13,2] = [[5,13,3,3,0,18,16,0]] ∧
    prefixPredecessors [5,13,3,3,0,18,16,0] = [[2,16,11,1,0,9,8,0]] ∧
    prefixPredecessors [2,16,11,1,0,9,8,0] = [[1,8,5,10,9,14,3,10]] ∧
    prefixPredecessors [1,8,5,10,9,14,3,10] = [] ∧
    prefixPredecessors [11,6,7,6,1,17,13,11] = [[5,13,3,3,0,18,16,5]] ∧
    prefixPredecessors [5,13,3,3,0,18,16,5] = [[2,16,11,1,0,9,8,2]] ∧
    prefixPredecessors [2,16,11,1,0,9,8,2] = [[1,8,5,10,9,14,3,11]] ∧
    prefixPredecessors [1,8,5,10,9,14,3,11] = [] := by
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
    prefixPredecessors [11,6,7,6,10,8,4,2] = [[5,13,3,3,5,4,2,1]] ∧
    prefixPredecessors [5,13,3,3,5,4,2,1] = [[2,16,11,1,2,12,0,10]] ∧
    prefixPredecessors [2,16,11,1,2,12,0,10] = [[1,8,5,10,10,15,9,14]] ∧
    prefixPredecessors [1,8,5,10,10,15,9,14] = [] ∧
    prefixPredecessors [11,6,7,6,10,8,4,11] = [[5,13,3,3,5,4,2,5]] ∧
    prefixPredecessors [5,13,3,3,5,4,2,5] = [[2,16,11,1,2,12,0,12]] ∧
    prefixPredecessors [2,16,11,1,2,12,0,12] = [[1,8,5,10,10,15,9,15]] ∧
    prefixPredecessors [1,8,5,10,10,15,9,15] = [] ∧
    prefixPredecessors [11,6,7,6,10,8,13,2] = [[5,13,3,3,5,4,6,11]] ∧
    prefixPredecessors [5,13,3,3,5,4,6,11] = [[2,16,11,1,2,12,2,15]] ∧
    prefixPredecessors [2,16,11,1,2,12,2,15] = [[1,8,5,10,10,15,10,17]] ∧
    prefixPredecessors [1,8,5,10,10,15,10,17] = [] ∧
    prefixPredecessors [11,6,7,6,10,8,13,11] = [[5,13,3,3,5,4,6,15]] ∧
    prefixPredecessors [5,13,3,3,5,4,6,15] = [[2,16,11,1,2,12,2,17]] ∧
    prefixPredecessors [2,16,11,1,2,12,2,17] = [[1,8,5,10,10,15,10,18]] ∧
    prefixPredecessors [1,8,5,10,10,15,10,18] = [] ∧
    prefixPredecessors [11,6,7,6,10,17,4,2] = [[5,13,3,3,5,8,12,0]] ∧
    prefixPredecessors [5,13,3,3,5,8,12,0] = [[2,16,11,1,2,14,5,10]] ∧
    prefixPredecessors [2,16,11,1,2,14,5,10] = [[1,8,5,10,10,16,12,4]] ∧
    prefixPredecessors [1,8,5,10,10,16,12,4] = [] ∧
    prefixPredecessors [11,6,7,6,10,17,4,11] = [[5,13,3,3,5,8,12,5]] ∧
    prefixPredecessors [5,13,3,3,5,8,12,5] = [[2,16,11,1,2,14,5,12]] ∧
    prefixPredecessors [2,16,11,1,2,14,5,12] = [[1,8,5,10,10,16,12,5]] ∧
    prefixPredecessors [1,8,5,10,10,16,12,5] = [] ∧
    prefixPredecessors [11,6,7,6,10,17,13,2] = [[5,13,3,3,5,8,16,10]] ∧
    prefixPredecessors [5,13,3,3,5,8,16,10] = [[2,16,11,1,2,14,7,15]] ∧
    prefixPredecessors [2,16,11,1,2,14,7,15] = [[1,8,5,10,10,16,13,7]] ∧
    prefixPredecessors [1,8,5,10,10,16,13,7] = [] ∧
    prefixPredecessors [11,6,7,6,10,17,13,11] = [[5,13,3,3,5,8,16,15]] ∧
    prefixPredecessors [5,13,3,3,5,8,16,15] = [[2,16,11,1,2,14,7,17]] ∧
    prefixPredecessors [2,16,11,1,2,14,7,17] = [[1,8,5,10,10,16,13,8]] ∧
    prefixPredecessors [1,8,5,10,10,16,13,8] = [] := by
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
    prefixPredecessors [11,6,7,15,1,8,4,2] = [[5,13,3,7,10,13,11,10]] ∧
    prefixPredecessors [5,13,3,7,10,13,11,10] = [[2,16,11,3,5,6,15,14]] ∧
    prefixPredecessors [2,16,11,3,5,6,15,14] = [[1,8,5,11,12,2,17,16]] ∧
    prefixPredecessors [1,8,5,11,12,2,17,16] = [] ∧
    prefixPredecessors [11,6,7,15,1,8,4,11] = [[5,13,3,7,10,13,11,15]] ∧
    prefixPredecessors [5,13,3,7,10,13,11,15] = [[2,16,11,3,5,6,15,17]] ∧
    prefixPredecessors [2,16,11,3,5,6,15,17] = [[1,8,5,11,12,2,17,18]] ∧
    prefixPredecessors [1,8,5,11,12,2,17,18] = [] ∧
    prefixPredecessors [11,6,7,15,1,8,13,2] = [[5,13,3,7,10,13,16,0]] ∧
    prefixPredecessors [5,13,3,7,10,13,16,0] = [] ∧
    prefixPredecessors [11,6,7,15,1,8,13,11] = [[5,13,3,7,10,13,16,5]] ∧
    prefixPredecessors [5,13,3,7,10,13,16,5] = [[2,16,11,3,5,6,18,2]] ∧
    prefixPredecessors [2,16,11,3,5,6,18,2] = [] ∧
    prefixPredecessors [11,6,7,15,1,17,4,2] = [[5,13,3,7,10,18,1,11]] ∧
    prefixPredecessors [5,13,3,7,10,18,1,11] = [[2,16,11,3,5,9,0,15]] ∧
    prefixPredecessors [2,16,11,3,5,9,0,15] = [[1,8,5,11,12,4,0,7]] ∧
    prefixPredecessors [1,8,5,11,12,4,0,7] = [] ∧
    prefixPredecessors [11,6,7,15,1,17,4,11] = [[5,13,3,7,10,18,1,15]] ∧
    prefixPredecessors [5,13,3,7,10,18,1,15] = [[2,16,11,3,5,9,0,17]] ∧
    prefixPredecessors [2,16,11,3,5,9,0,17] = [[1,8,5,11,12,4,0,8]] ∧
    prefixPredecessors [1,8,5,11,12,4,0,8] = [] ∧
    prefixPredecessors [11,6,7,15,1,17,13,2] = [[5,13,3,7,10,18,6,1]] ∧
    prefixPredecessors [5,13,3,7,10,18,6,1] = [[2,16,11,3,5,9,3,0]] ∧
    prefixPredecessors [2,16,11,3,5,9,3,0] = [[1,8,5,11,12,4,1,10],[1,8,5,11,12,9,1,0]] ∧
    prefixPredecessors [1,8,5,11,12,4,1,10] = [] ∧
    prefixPredecessors [1,8,5,11,12,9,1,0] = [] ∧
    prefixPredecessors [11,6,7,15,1,17,13,11] = [[5,13,3,7,10,18,6,5]] ∧
    prefixPredecessors [5,13,3,7,10,18,6,5] = [[2,16,11,3,5,9,3,2]] ∧
    prefixPredecessors [2,16,11,3,5,9,3,2] = [[1,8,5,11,12,4,1,11],[1,8,5,11,12,9,1,1]] ∧
    prefixPredecessors [1,8,5,11,12,4,1,11] = [] ∧
    prefixPredecessors [1,8,5,11,12,9,1,1] = [] ∧
    prefixPredecessors [11,6,7,15,10,8,4,2] = [[5,13,3,7,15,3,12,0]] := by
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
    prefixPredecessors [5,13,3,7,15,3,12,0] = [[2,16,11,3,7,11,15,9]] ∧
    prefixPredecessors [2,16,11,3,7,11,15,9] = [[1,8,5,11,13,5,7,9],[1,8,5,11,13,5,7,14]] ∧
    prefixPredecessors [1,8,5,11,13,5,7,9] = [] ∧
    prefixPredecessors [1,8,5,11,13,5,7,14] = [] ∧
    prefixPredecessors [11,6,7,15,10,8,4,11] = [[5,13,3,7,15,3,12,5]] ∧
    prefixPredecessors [5,13,3,7,15,3,12,5] = [[2,16,11,3,7,11,15,12]] ∧
    prefixPredecessors [2,16,11,3,7,11,15,12] = [[1,8,5,11,13,5,7,16]] ∧
    prefixPredecessors [1,8,5,11,13,5,7,16] = [] ∧
    prefixPredecessors [11,6,7,15,10,8,13,2] = [[5,13,3,7,15,3,16,10]] ∧
    prefixPredecessors [5,13,3,7,15,3,16,10] = [[2,16,11,3,7,11,17,14]] ∧
    prefixPredecessors [2,16,11,3,7,11,17,14] = [[1,8,5,11,13,5,8,17]] ∧
    prefixPredecessors [1,8,5,11,13,5,8,17] = [] ∧
    prefixPredecessors [11,6,7,15,10,8,13,11] = [[5,13,3,7,15,3,16,15]] ∧
    prefixPredecessors [5,13,3,7,15,3,16,15] = [[2,16,11,3,7,11,17,17]] ∧
    prefixPredecessors [2,16,11,3,7,11,17,17] = [[1,8,5,11,13,5,8,18]] ∧
    prefixPredecessors [1,8,5,11,13,5,8,18] = [] ∧
    prefixPredecessors [11,6,7,15,10,17,4,2] = [[5,13,3,7,15,8,2,1]] ∧
    prefixPredecessors [5,13,3,7,15,8,2,1] = [[2,16,11,3,7,14,0,10]] ∧
    prefixPredecessors [2,16,11,3,7,14,0,10] = [[1,8,5,11,13,6,10,4]] ∧
    prefixPredecessors [1,8,5,11,13,6,10,4] = [] ∧
    prefixPredecessors [11,6,7,15,10,17,4,11] = [[5,13,3,7,15,8,2,5]] ∧
    prefixPredecessors [5,13,3,7,15,8,2,5] = [[2,16,11,3,7,14,0,12]] ∧
    prefixPredecessors [2,16,11,3,7,14,0,12] = [[1,8,5,11,13,6,10,5]] ∧
    prefixPredecessors [1,8,5,11,13,6,10,5] = [] ∧
    prefixPredecessors [11,6,7,15,10,17,13,2] = [[5,13,3,7,15,8,6,11]] ∧
    prefixPredecessors [5,13,3,7,15,8,6,11] = [[2,16,11,3,7,14,2,15]] ∧
    prefixPredecessors [2,16,11,3,7,14,2,15] = [[1,8,5,11,13,6,11,7]] ∧
    prefixPredecessors [1,8,5,11,13,6,11,7] = [] ∧
    prefixPredecessors [11,6,7,15,10,17,13,11] = [[5,13,3,7,15,8,6,15]] ∧
    prefixPredecessors [5,13,3,7,15,8,6,15] = [[2,16,11,3,7,14,2,17]] ∧
    prefixPredecessors [2,16,11,3,7,14,2,17] = [[1,8,5,11,13,6,11,8]] ∧
    prefixPredecessors [1,8,5,11,13,6,11,8] = [] := by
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
    prefixPredecessors [11,6,16,6,1,8,4,2] = [[5,13,7,13,0,4,2,1]] ∧
    prefixPredecessors [5,13,7,13,0,4,2,1] = [[2,16,13,6,0,2,1,0]] ∧
    prefixPredecessors [2,16,13,6,0,2,1,0] = [] ∧
    prefixPredecessors [11,6,16,6,1,8,4,11] = [[5,13,7,13,0,4,2,5]] ∧
    prefixPredecessors [5,13,7,13,0,4,2,5] = [[2,16,13,6,0,2,1,2]] ∧
    prefixPredecessors [2,16,13,6,0,2,1,2] = [] ∧
    prefixPredecessors [11,6,16,6,1,8,13,2] = [[5,13,7,13,0,4,6,11]] ∧
    prefixPredecessors [5,13,7,13,0,4,6,11] = [[2,16,13,6,0,2,3,5]] ∧
    prefixPredecessors [2,16,13,6,0,2,3,5] = [] ∧
    prefixPredecessors [11,6,16,6,1,8,13,11] = [[5,13,7,13,0,4,6,15]] ∧
    prefixPredecessors [5,13,7,13,0,4,6,15] = [[2,16,13,6,0,2,3,7]] ∧
    prefixPredecessors [2,16,13,6,0,2,3,7] = [] ∧
    prefixPredecessors [11,6,16,6,1,17,4,2] = [[5,13,7,13,0,8,12,0]] ∧
    prefixPredecessors [5,13,7,13,0,8,12,0] = [[2,16,13,6,0,4,6,0]] ∧
    prefixPredecessors [2,16,13,6,0,4,6,0] = [] ∧
    prefixPredecessors [11,6,16,6,1,17,4,11] = [[5,13,7,13,0,8,12,5]] ∧
    prefixPredecessors [5,13,7,13,0,8,12,5] = [[2,16,13,6,0,4,6,2]] ∧
    prefixPredecessors [2,16,13,6,0,4,6,2] = [] ∧
    prefixPredecessors [11,6,16,6,1,17,13,2] = [[5,13,7,13,0,8,16,10]] ∧
    prefixPredecessors [5,13,7,13,0,8,16,10] = [[2,16,13,6,0,4,8,5]] ∧
    prefixPredecessors [2,16,13,6,0,4,8,5] = [] ∧
    prefixPredecessors [11,6,16,6,1,17,13,11] = [[5,13,7,13,0,8,16,15]] ∧
    prefixPredecessors [5,13,7,13,0,8,16,15] = [[2,16,13,6,0,4,8,7]] ∧
    prefixPredecessors [2,16,13,6,0,4,8,7] = [] ∧
    prefixPredecessors [11,6,16,6,10,8,4,2] = [[5,13,7,13,4,14,1,11]] ∧
    prefixPredecessors [5,13,7,13,4,14,1,11] = [[2,16,13,6,2,7,0,15]] ∧
    prefixPredecessors [2,16,13,6,2,7,0,15] = [[1,8,6,13,0,13,9,17]] ∧
    prefixPredecessors [1,8,6,13,0,13,9,17] = [] ∧
    prefixPredecessors [11,6,16,6,10,8,4,11] = [[5,13,7,13,4,14,1,15]] ∧
    prefixPredecessors [5,13,7,13,4,14,1,15] = [[2,16,13,6,2,7,0,17]] ∧
    prefixPredecessors [2,16,13,6,2,7,0,17] = [[1,8,6,13,0,13,9,18]] ∧
    prefixPredecessors [1,8,6,13,0,13,9,18] = [] := by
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
    prefixPredecessors [11,6,16,6,10,8,13,2] = [[5,13,7,13,4,14,6,1]] ∧
    prefixPredecessors [5,13,7,13,4,14,6,1] = [[2,16,13,6,2,7,3,0]] ∧
    prefixPredecessors [2,16,13,6,2,7,3,0] = [] ∧
    prefixPredecessors [11,6,16,6,10,8,13,11] = [[5,13,7,13,4,14,6,5]] ∧
    prefixPredecessors [5,13,7,13,4,14,6,5] = [[2,16,13,6,2,7,3,2]] ∧
    prefixPredecessors [2,16,13,6,2,7,3,2] = [[1,8,6,13,0,13,11,0]] ∧
    prefixPredecessors [1,8,6,13,0,13,11,0] = [] ∧
    prefixPredecessors [11,6,16,6,10,17,4,2] = [[5,13,7,13,4,18,11,10]] ∧
    prefixPredecessors [5,13,7,13,4,18,11,10] = [[2,16,13,6,2,9,5,15]] ∧
    prefixPredecessors [2,16,13,6,2,9,5,15] = [[1,8,6,13,0,9,12,17],[1,8,6,13,0,14,12,7]] ∧
    prefixPredecessors [1,8,6,13,0,9,12,17] = [] ∧
    prefixPredecessors [1,8,6,13,0,14,12,7] = [] ∧
    prefixPredecessors [11,6,16,6,10,17,4,11] = [[5,13,7,13,4,18,11,15]] ∧
    prefixPredecessors [5,13,7,13,4,18,11,15] = [[2,16,13,6,2,9,5,17]] ∧
    prefixPredecessors [2,16,13,6,2,9,5,17] = [[1,8,6,13,0,9,12,18],[1,8,6,13,0,14,12,8]] ∧
    prefixPredecessors [1,8,6,13,0,9,12,18] = [] ∧
    prefixPredecessors [1,8,6,13,0,14,12,8] = [] ∧
    prefixPredecessors [11,6,16,6,10,17,13,2] = [[5,13,7,13,4,18,16,0]] ∧
    prefixPredecessors [5,13,7,13,4,18,16,0] = [[2,16,13,6,2,9,8,0]] ∧
    prefixPredecessors [2,16,13,6,2,9,8,0] = [[1,8,6,13,0,14,13,9]] ∧
    prefixPredecessors [1,8,6,13,0,14,13,9] = [] ∧
    prefixPredecessors [11,6,16,6,10,17,13,11] = [[5,13,7,13,4,18,16,5]] ∧
    prefixPredecessors [5,13,7,13,4,18,16,5] = [[2,16,13,6,2,9,8,2]] ∧
    prefixPredecessors [2,16,13,6,2,9,8,2] = [[1,8,6,13,0,9,14,0],[1,8,6,13,0,14,13,10]] ∧
    prefixPredecessors [1,8,6,13,0,9,14,0] = [] ∧
    prefixPredecessors [1,8,6,13,0,14,13,10] = [] ∧
    prefixPredecessors [11,6,16,15,1,8,4,2] = [[5,13,7,17,10,3,12,0]] ∧
    prefixPredecessors [5,13,7,17,10,3,12,0] = [] ∧
    prefixPredecessors [11,6,16,15,1,8,4,11] = [[5,13,7,17,10,3,12,5]] ∧
    prefixPredecessors [5,13,7,17,10,3,12,5] = [[2,16,13,8,5,1,16,2]] ∧
    prefixPredecessors [2,16,13,8,5,1,16,2] = [[1,8,6,14,2,0,18,0]] ∧
    prefixPredecessors [1,8,6,14,2,0,18,0] = [] := by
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

#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows07.rows_15

end Actual196CommonHeadEighteenThirdSavedRows07
