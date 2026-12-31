import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows03

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [5,13,6,15,4,14,8,12] = [[2,16,12,17,1,17,3,16]] ∧
    prefixPredecessors [2,16,12,17,1,17,3,16] = [[1,8,6,8,10,18,1,8]] ∧
    prefixPredecessors [11,6,14,10,10,8,18,13] = [[5,13,6,15,4,14,8,16]] ∧
    prefixPredecessors [5,13,6,15,4,14,8,16] = [[2,16,12,17,1,17,3,18]] ∧
    prefixPredecessors [2,16,12,17,1,17,3,18] = [[1,8,6,8,10,18,1,9]] ∧
    prefixPredecessors [1,8,6,8,10,18,1,9] = [] ∧
    prefixPredecessors [11,6,14,10,10,17,18,4] = [[5,13,6,15,4,18,18,11]] ∧
    prefixPredecessors [5,13,6,15,4,18,18,11] = [] ∧
    prefixPredecessors [11,6,14,10,10,17,18,13] = [[5,13,6,15,4,18,18,16]] ∧
    prefixPredecessors [5,13,6,15,4,18,18,16] = [] ∧
    prefixPredecessors [11,15,5,1,1,8,9,4] = [[5,17,12,0,0,14,4,2],[5,17,12,0,0,14,9,1]] ∧
    prefixPredecessors [5,17,12,0,0,14,4,2] = [[2,18,15,9,9,16,11,10]] ∧
    prefixPredecessors [5,17,12,0,0,14,9,1] = [[2,18,15,9,9,16,14,0]] ∧
    prefixPredecessors [2,18,15,9,9,16,14,0] = [[1,9,7,9,9,18,6,10],[1,9,7,9,14,17,16,9]] ∧
    prefixPredecessors [1,9,7,9,9,18,6,10] = [] ∧
    prefixPredecessors [1,9,7,9,14,17,16,9] = [] ∧
    prefixPredecessors [11,15,5,1,1,8,18,4] = [[5,17,12,0,0,14,8,12]] ∧
    prefixPredecessors [5,17,12,0,0,14,8,12] = [[2,18,15,9,9,16,13,15]] ∧
    prefixPredecessors [11,15,5,1,1,8,18,13] = [[5,17,12,0,0,14,8,16]] ∧
    prefixPredecessors [5,17,12,0,0,14,8,16] = [[2,18,15,9,9,16,13,17]] ∧
    prefixPredecessors [11,15,5,1,1,17,18,4] = [[5,17,12,0,0,18,18,11]] ∧
    prefixPredecessors [5,17,12,0,0,18,18,11] = [[2,18,15,9,9,18,18,15]] ∧
    prefixPredecessors [2,18,15,9,9,18,18,15] = [[1,9,7,9,14,18,18,17]] ∧
    prefixPredecessors [1,9,7,9,14,18,18,17] = [] ∧
    prefixPredecessors [11,15,5,1,1,17,18,13] = [[5,17,12,0,0,18,18,16]] ∧
    prefixPredecessors [5,17,12,0,0,18,18,16] = [[2,18,15,9,9,18,18,17]] ∧
    prefixPredecessors [11,15,5,1,10,8,9,4] = [[5,17,12,0,5,4,4,12]] ∧
    prefixPredecessors [5,17,12,0,5,4,4,12] = [[2,18,15,9,12,1,12,5]] ∧
    prefixPredecessors [11,15,5,1,10,8,18,4] = [[5,17,12,0,5,4,9,2]] ∧
    prefixPredecessors [5,17,12,0,5,4,9,2] = [[2,18,15,9,12,1,9,11],[2,18,15,9,12,1,14,10]] ∧
    prefixPredecessors [2,18,15,9,12,1,9,11] = [[1,9,7,9,16,0,4,15],[1,9,7,14,15,10,4,5],[1,9,7,14,15,10,9,5]] ∧
    prefixPredecessors [11,15,5,1,10,8,18,13] = [[5,17,12,0,5,4,9,6]] := by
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
    prefixPredecessors [5,17,12,0,5,4,9,6] = [[2,18,15,9,12,1,9,13],[2,18,15,9,12,1,14,12]] ∧
    prefixPredecessors [2,18,15,9,12,1,9,13] = [[1,9,7,9,16,0,4,16],[1,9,7,14,15,10,4,6],[1,9,7,14,15,10,9,6]] ∧
    prefixPredecessors [1,9,7,14,15,10,9,6] = [] ∧
    prefixPredecessors [11,15,5,1,10,17,18,4] = [] ∧
    prefixPredecessors [11,15,5,1,10,17,18,13] = [] ∧
    prefixPredecessors [11,15,5,10,1,8,9,4] = [[5,17,12,4,10,13,14,1]] ∧
    prefixPredecessors [5,17,12,4,10,13,14,1] = [[2,18,15,11,14,16,6,10]] ∧
    prefixPredecessors [11,15,5,10,1,8,18,4] = [[5,17,12,4,10,13,18,11]] ∧
    prefixPredecessors [5,17,12,4,10,13,18,11] = [[2,18,15,11,14,16,8,15]] ∧
    prefixPredecessors [11,15,5,10,1,8,18,13] = [[5,17,12,4,10,13,18,16]] ∧
    prefixPredecessors [5,17,12,4,10,13,18,16] = [[2,18,15,11,14,16,8,18]] ∧
    prefixPredecessors [2,18,15,11,14,16,8,18] = [[1,9,7,15,16,17,13,18]] ∧
    prefixPredecessors [11,15,5,10,1,17,18,4] = [[5,17,12,4,10,18,8,12]] ∧
    prefixPredecessors [5,17,12,4,10,18,8,12] = [[2,18,15,11,14,18,13,15]] ∧
    prefixPredecessors [11,15,5,10,1,17,18,13] = [[5,17,12,4,10,18,8,16]] ∧
    prefixPredecessors [5,17,12,4,10,18,8,16] = [[2,18,15,11,14,18,13,17]] ∧
    prefixPredecessors [11,15,5,10,10,8,9,4] = [[5,17,12,4,15,3,9,12],[5,17,12,4,15,3,14,11]] ∧
    prefixPredecessors [5,17,12,4,15,3,9,12] = [[2,18,15,11,17,1,4,16]] ∧
    prefixPredecessors [2,18,15,11,17,1,4,16] = [[1,9,7,15,18,0,2,8]] ∧
    prefixPredecessors [1,9,7,15,18,0,2,8] = [] ∧
    prefixPredecessors [5,17,12,4,15,3,14,11] = [[2,18,15,11,17,1,7,5]] ∧
    prefixPredecessors [11,15,5,10,10,8,18,4] = [] ∧
    prefixPredecessors [11,15,5,10,10,8,18,13] = [] ∧
    prefixPredecessors [11,15,5,10,10,17,18,4] = [[5,17,12,4,15,8,9,2]] ∧
    prefixPredecessors [5,17,12,4,15,8,9,2] = [[2,18,15,11,17,3,9,11],[2,18,15,11,17,3,14,10]] ∧
    prefixPredecessors [2,18,15,11,17,3,9,11] = [[1,9,7,15,18,1,4,15]] ∧
    prefixPredecessors [11,15,5,10,10,17,18,13] = [[5,17,12,4,15,8,9,6]] ∧
    prefixPredecessors [5,17,12,4,15,8,9,6] = [[2,18,15,11,17,3,9,13],[2,18,15,11,17,3,14,12]] ∧
    prefixPredecessors [2,18,15,11,17,3,9,13] = [[1,9,7,15,18,1,4,16]] ∧
    prefixPredecessors [11,15,14,1,1,8,9,4] = [[5,17,16,10,0,4,4,12]] ∧
    prefixPredecessors [5,17,16,10,0,4,4,12] = [[2,18,17,14,9,11,11,15]] ∧
    prefixPredecessors [11,15,14,1,1,8,18,4] = [[5,17,16,10,0,4,9,2]] := by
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
    prefixPredecessors [5,17,16,10,0,4,9,2] = [[2,18,17,14,9,11,14,0]] ∧
    prefixPredecessors [11,15,14,1,1,8,18,13] = [[5,17,16,10,0,4,9,6]] ∧
    prefixPredecessors [5,17,16,10,0,4,9,6] = [[2,18,17,14,9,11,14,2]] ∧
    prefixPredecessors [11,15,14,1,1,17,18,4] = [] ∧
    prefixPredecessors [11,15,14,1,1,17,18,13] = [] ∧
    prefixPredecessors [11,15,14,1,10,8,9,4] = [[5,17,16,10,4,14,4,2],[5,17,16,10,4,14,9,1]] ∧
    prefixPredecessors [5,17,16,10,4,14,4,2] = [[2,18,17,14,11,16,11,10]] ∧
    prefixPredecessors [5,17,16,10,4,14,9,1] = [[2,18,17,14,11,16,14,0]] ∧
    prefixPredecessors [2,18,17,14,11,16,14,0] = [[1,9,8,17,5,8,7,0]] ∧
    prefixPredecessors [1,9,8,17,5,8,7,0] = [] ∧
    prefixPredecessors [11,15,14,1,10,8,18,4] = [[5,17,16,10,4,14,8,12]] ∧
    prefixPredecessors [5,17,16,10,4,14,8,12] = [[2,18,17,14,11,16,13,15]] ∧
    prefixPredecessors [11,15,14,1,10,8,18,13] = [[5,17,16,10,4,14,8,16]] ∧
    prefixPredecessors [5,17,16,10,4,14,8,16] = [[2,18,17,14,11,16,13,17]] ∧
    prefixPredecessors [11,15,14,1,10,17,18,4] = [[5,17,16,10,4,18,18,11]] ∧
    prefixPredecessors [5,17,16,10,4,18,18,11] = [[2,18,17,14,11,18,18,15]] ∧
    prefixPredecessors [2,18,17,14,11,18,18,15] = [[1,9,8,17,5,9,9,7]] ∧
    prefixPredecessors [11,15,14,1,10,17,18,13] = [[5,17,16,10,4,18,18,16]] ∧
    prefixPredecessors [5,17,16,10,4,18,18,16] = [[2,18,17,14,11,18,18,17]] ∧
    prefixPredecessors [11,15,14,10,1,8,9,4] = [[5,17,16,14,10,3,9,12],[5,17,16,14,10,3,14,11]] ∧
    prefixPredecessors [5,17,16,14,10,3,9,12] = [[2,18,17,16,14,11,4,6],[2,18,17,16,14,11,9,5]] ∧
    prefixPredecessors [2,18,17,16,14,11,4,6] = [[1,9,8,18,6,15,11,12]] ∧
    prefixPredecessors [5,17,16,14,10,3,14,11] = [[2,18,17,16,14,11,6,15]] ∧
    prefixPredecessors [11,15,14,10,1,8,18,4] = [] ∧
    prefixPredecessors [11,15,14,10,1,8,18,13] = [] ∧
    prefixPredecessors [11,15,14,10,1,17,18,4] = [[5,17,16,14,10,8,9,2]] ∧
    prefixPredecessors [5,17,16,14,10,8,9,2] = [[2,18,17,16,14,13,14,0]] ∧
    prefixPredecessors [11,15,14,10,1,17,18,13] = [[5,17,16,14,10,8,9,6]] ∧
    prefixPredecessors [5,17,16,14,10,8,9,6] = [[2,18,17,16,14,13,14,2]] ∧
    prefixPredecessors [11,15,14,10,10,8,9,4] = [[5,17,16,14,14,13,14,1]] ∧
    prefixPredecessors [5,17,16,14,14,13,14,1] = [[2,18,17,16,16,16,6,10]] ∧
    prefixPredecessors [11,15,14,10,10,8,18,4] = [[5,17,16,14,14,13,18,11]] := by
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
    prefixPredecessors [5,17,16,14,14,13,18,11] = [[2,18,17,16,16,16,8,15]] ∧
    prefixPredecessors [11,15,14,10,10,8,18,13] = [[5,17,16,14,14,13,18,16]] ∧
    prefixPredecessors [5,17,16,14,14,13,18,16] = [[2,18,17,16,16,16,8,18]] ∧
    prefixPredecessors [2,18,17,16,16,16,8,18] = [] ∧
    prefixPredecessors [11,15,14,10,10,17,18,4] = [[5,17,16,14,14,18,8,12]] ∧
    prefixPredecessors [5,17,16,14,14,18,8,12] = [[2,18,17,16,16,18,13,15]] ∧
    prefixPredecessors [11,15,14,10,10,17,18,13] = [[5,17,16,14,14,18,8,16]] ∧
    prefixPredecessors [5,17,16,14,14,18,8,16] = [[2,18,17,16,16,18,13,17]] ∧
    prefixPredecessors [2,8,11,6,2,14,17,3] = [[1,4,5,13,0,17,8,1]] ∧
    prefixPredecessors [1,4,5,13,0,17,8,1] = [] ∧
    prefixPredecessors [4,17,2,13,5,14,14,18] = [] ∧
    prefixPredecessors [18,5,1,5,7,2,8,9] = [[9,2,10,12,3,1,4,4]] ∧
    prefixPredecessors [9,2,10,12,3,1,4,4] = [[4,11,4,16,1,0,12,1]] ∧
    prefixPredecessors [4,11,4,16,1,0,12,1] = [[2,5,12,7,10,9,15,10]] ∧
    prefixPredecessors [2,5,12,7,10,9,15,10] = [[1,2,16,3,5,4,17,14]] ∧
    prefixPredecessors [1,2,16,3,5,4,17,14] = [] ∧
    prefixPredecessors [18,5,1,5,7,2,8,18] = [[9,2,10,12,3,1,4,9]] ∧
    prefixPredecessors [9,2,10,12,3,1,4,9] = [[4,11,4,16,1,0,12,4],[4,11,4,16,1,0,12,9]] ∧
    prefixPredecessors [4,11,4,16,1,0,12,4] = [[2,5,12,7,10,9,15,11]] ∧
    prefixPredecessors [2,5,12,7,10,9,15,11] = [[1,2,16,3,5,4,17,15]] ∧
    prefixPredecessors [1,2,16,3,5,4,17,15] = [] ∧
    prefixPredecessors [4,11,4,16,1,0,12,9] = [[2,5,12,7,10,9,15,14]] ∧
    prefixPredecessors [2,5,12,7,10,9,15,14] = [[1,2,16,3,5,4,17,16]] ∧
    prefixPredecessors [1,2,16,3,5,4,17,16] = [] ∧
    prefixPredecessors [18,5,1,5,7,2,17,18] = [] ∧
    prefixPredecessors [18,5,1,5,7,11,8,9] = [[9,2,10,12,3,5,14,4],[9,2,10,12,3,5,14,9]] ∧
    prefixPredecessors [9,2,10,12,3,5,14,4] = [[4,11,4,16,1,2,17,1]] ∧
    prefixPredecessors [4,11,4,16,1,2,17,1] = [[2,5,12,7,10,10,18,0]] ∧
    prefixPredecessors [2,5,12,7,10,10,18,0] = [[1,2,16,3,5,5,9,0]] ∧
    prefixPredecessors [1,2,16,3,5,5,9,0] = [] ∧
    prefixPredecessors [9,2,10,12,3,5,14,9] = [[4,11,4,16,1,2,17,4],[4,11,4,16,1,2,17,9]] ∧
    prefixPredecessors [4,11,4,16,1,2,17,4] = [[2,5,12,7,10,10,18,1]] := by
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
    prefixPredecessors [2,5,12,7,10,10,18,1] = [[1,2,16,3,5,5,9,0]] ∧
    prefixPredecessors [4,11,4,16,1,2,17,9] = [[2,5,12,7,10,10,18,4],[2,5,12,7,10,10,18,9]] ∧
    prefixPredecessors [2,5,12,7,10,10,18,4] = [[1,2,16,3,5,5,9,2]] ∧
    prefixPredecessors [1,2,16,3,5,5,9,2] = [] ∧
    prefixPredecessors [2,5,12,7,10,10,18,9] = [[1,2,16,3,5,5,9,4]] ∧
    prefixPredecessors [1,2,16,3,5,5,9,4] = [] ∧
    prefixPredecessors [18,5,1,5,7,11,8,18] = [[9,2,10,12,3,5,14,8]] ∧
    prefixPredecessors [9,2,10,12,3,5,14,8] = [[4,11,4,16,1,2,17,3]] ∧
    prefixPredecessors [4,11,4,16,1,2,17,3] = [[2,5,12,7,10,10,18,1]] ∧
    prefixPredecessors [18,5,1,5,7,11,17,18] = [[9,2,10,12,3,5,18,18]] ∧
    prefixPredecessors [9,2,10,12,3,5,18,18] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,8,9] = [[9,2,10,12,7,11,3,9],[9,2,10,12,7,11,3,14]] ∧
    prefixPredecessors [9,2,10,12,7,11,3,9] = [[4,11,4,16,3,5,11,14]] ∧
    prefixPredecessors [9,2,10,12,7,11,3,14] = [[4,11,4,16,3,5,11,16]] ∧
    prefixPredecessors [4,11,4,16,3,5,11,16] = [[2,5,12,7,11,12,5,8]] ∧
    prefixPredecessors [2,5,12,7,11,12,5,8] = [[1,2,16,3,5,16,2,4]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,4] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,8,18] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,17,18] = [[9,2,10,12,7,11,8,9]] ∧
    prefixPredecessors [9,2,10,12,7,11,8,9] = [[4,11,4,16,3,5,14,4],[4,11,4,16,3,5,14,9]] ∧
    prefixPredecessors [4,11,4,16,3,5,14,4] = [[2,5,12,7,11,12,6,12]] ∧
    prefixPredecessors [2,5,12,7,11,12,6,12] = [[1,2,16,3,5,16,2,16]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,16] = [] ∧
    prefixPredecessors [4,11,4,16,3,5,14,9] = [[2,5,12,7,11,12,6,9],[2,5,12,7,11,12,6,14]] ∧
    prefixPredecessors [2,5,12,7,11,12,6,9] = [[1,2,16,3,5,16,2,9],[1,2,16,3,5,16,2,14]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,9] = [] ∧
    prefixPredecessors [1,2,16,3,5,16,2,14] = [] ∧
    prefixPredecessors [2,5,12,7,11,12,6,14] = [[1,2,16,3,5,16,2,17]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,17] = [] ∧
    prefixPredecessors [18,5,1,5,16,11,8,9] = [[9,2,10,12,7,15,13,14]] ∧
    prefixPredecessors [9,2,10,12,7,15,13,14] = [[4,11,4,16,3,7,16,16]] ∧
    prefixPredecessors [4,11,4,16,3,7,16,16] = [[2,5,12,7,11,13,7,18]] := by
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
    prefixPredecessors [2,5,12,7,11,13,7,18] = [[1,2,16,3,5,16,13,8]] ∧
    prefixPredecessors [18,5,1,5,16,11,8,18] = [[9,2,10,12,7,15,13,18]] ∧
    prefixPredecessors [9,2,10,12,7,15,13,18] = [[4,11,4,16,3,7,16,18]] ∧
    prefixPredecessors [4,11,4,16,3,7,16,18] = [] ∧
    prefixPredecessors [18,5,1,5,16,11,17,18] = [[9,2,10,12,7,15,18,8]] ∧
    prefixPredecessors [9,2,10,12,7,15,18,8] = [] ∧
    prefixPredecessors [18,5,1,14,7,2,8,9] = [[9,2,10,16,13,0,14,4],[9,2,10,16,13,0,14,9]] ∧
    prefixPredecessors [9,2,10,16,13,0,14,4] = [[4,11,4,18,6,0,7,2]] ∧
    prefixPredecessors [4,11,4,18,6,0,7,2] = [] ∧
    prefixPredecessors [9,2,10,16,13,0,14,9] = [[4,11,4,18,6,0,7,4]] ∧
    prefixPredecessors [4,11,4,18,6,0,7,4] = [] ∧
    prefixPredecessors [18,5,1,14,7,2,8,18] = [[9,2,10,16,13,0,14,8]] ∧
    prefixPredecessors [9,2,10,16,13,0,14,8] = [[4,11,4,18,6,0,7,4]] ∧
    prefixPredecessors [18,5,1,14,7,2,17,18] = [[9,2,10,16,13,0,18,18]] ∧
    prefixPredecessors [9,2,10,16,13,0,18,18] = [[4,11,4,18,6,0,9,9]] ∧
    prefixPredecessors [4,11,4,18,6,0,9,9] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,8,9] = [[9,2,10,16,13,5,4,4]] ∧
    prefixPredecessors [9,2,10,16,13,5,4,4] = [[4,11,4,18,6,2,12,1]] ∧
    prefixPredecessors [4,11,4,18,6,2,12,1] = [[2,5,12,8,13,0,16,0]] ∧
    prefixPredecessors [2,5,12,8,13,0,16,0] = [[1,2,16,3,16,9,17,9]] ∧
    prefixPredecessors [1,2,16,3,16,9,17,9] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,8,18] = [[9,2,10,16,13,5,4,9]] ∧
    prefixPredecessors [9,2,10,16,13,5,4,9] = [[4,11,4,18,6,2,12,4],[4,11,4,18,6,2,12,9]] ∧
    prefixPredecessors [4,11,4,18,6,2,12,4] = [[2,5,12,8,13,0,16,1]] ∧
    prefixPredecessors [2,5,12,8,13,0,16,1] = [[1,2,16,3,16,9,17,10]] ∧
    prefixPredecessors [1,2,16,3,16,9,17,10] = [] ∧
    prefixPredecessors [4,11,4,18,6,2,12,9] = [[2,5,12,8,13,0,16,4],[2,5,12,8,13,0,16,9]] ∧
    prefixPredecessors [2,5,12,8,13,0,16,4] = [[1,2,16,3,16,9,17,11]] ∧
    prefixPredecessors [1,2,16,3,16,9,17,11] = [] ∧
    prefixPredecessors [2,5,12,8,13,0,16,9] = [[1,2,16,3,16,9,17,14]] ∧
    prefixPredecessors [1,2,16,3,16,9,17,14] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,17,18] = [] := by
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
    prefixPredecessors [18,5,1,14,16,2,8,9] = [[9,2,10,16,17,10,13,14]] ∧
    prefixPredecessors [9,2,10,16,17,10,13,14] = [[4,11,4,18,8,5,6,17]] ∧
    prefixPredecessors [4,11,4,18,8,5,6,17] = [[2,5,12,8,14,2,3,8]] ∧
    prefixPredecessors [2,5,12,8,14,2,3,8] = [[1,2,16,3,17,0,11,13]] ∧
    prefixPredecessors [18,5,1,14,16,2,8,18] = [[9,2,10,16,17,10,13,18]] ∧
    prefixPredecessors [9,2,10,16,17,10,13,18] = [] ∧
    prefixPredecessors [18,5,1,14,16,2,17,18] = [[9,2,10,16,17,10,18,8]] ∧
    prefixPredecessors [9,2,10,16,17,10,18,8] = [[4,11,4,18,8,5,9,4]] ∧
    prefixPredecessors [18,5,1,14,16,11,8,9] = [[9,2,10,16,17,15,3,9],[9,2,10,16,17,15,3,14]] ∧
    prefixPredecessors [9,2,10,16,17,15,3,9] = [[4,11,4,18,8,7,11,14]] ∧
    prefixPredecessors [9,2,10,16,17,15,3,14] = [[4,11,4,18,8,7,11,16]] ∧
    prefixPredecessors [4,11,4,18,8,7,11,16] = [[2,5,12,8,14,3,5,18]] ∧
    prefixPredecessors [2,5,12,8,14,3,5,18] = [] ∧
    prefixPredecessors [18,5,1,14,16,11,8,18] = [] ∧
    prefixPredecessors [18,5,1,14,16,11,17,18] = [[9,2,10,16,17,15,8,9]] ∧
    prefixPredecessors [9,2,10,16,17,15,8,9] = [[4,11,4,18,8,7,14,4],[4,11,4,18,8,7,14,9]] ∧
    prefixPredecessors [4,11,4,18,8,7,14,4] = [[2,5,12,8,14,3,7,2]] ∧
    prefixPredecessors [2,5,12,8,14,3,7,2] = [[1,2,16,3,17,1,3,11]] ∧
    prefixPredecessors [1,2,16,3,17,1,3,11] = [] ∧
    prefixPredecessors [4,11,4,18,8,7,14,9] = [[2,5,12,8,14,3,7,4]] ∧
    prefixPredecessors [2,5,12,8,14,3,7,4] = [[1,2,16,3,17,1,3,12]] ∧
    prefixPredecessors [1,2,16,3,17,1,3,12] = [] ∧
    prefixPredecessors [18,5,10,5,7,2,8,9] = [[9,2,15,2,3,11,3,9],[9,2,15,2,3,11,3,14]] ∧
    prefixPredecessors [9,2,15,2,3,11,3,9] = [[4,11,7,1,1,15,11,4],[4,11,7,1,1,15,11,9]] ∧
    prefixPredecessors [4,11,7,1,1,15,11,9] = [[2,5,13,10,0,7,15,14]] ∧
    prefixPredecessors [2,5,13,10,0,7,15,14] = [[1,2,16,14,9,13,7,7]] ∧
    prefixPredecessors [1,2,16,14,9,13,7,7] = [] ∧
    prefixPredecessors [9,2,15,2,3,11,3,14] = [[4,11,7,1,1,15,11,6]] ∧
    prefixPredecessors [4,11,7,1,1,15,11,6] = [[2,5,13,10,0,7,15,12]] ∧
    prefixPredecessors [2,5,13,10,0,7,15,12] = [[1,2,16,14,9,13,7,6]] ∧
    prefixPredecessors [1,2,16,14,9,13,7,6] = [] ∧
    prefixPredecessors [18,5,10,5,7,2,8,18] = [] := by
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
    prefixPredecessors [18,5,10,5,7,2,17,18] = [[9,2,15,2,3,11,8,9]] ∧
    prefixPredecessors [9,2,15,2,3,11,8,9] = [[4,11,7,1,1,15,13,14]] ∧
    prefixPredecessors [4,11,7,1,1,15,13,14] = [[2,5,13,10,0,7,16,16]] ∧
    prefixPredecessors [2,5,13,10,0,7,16,16] = [[1,2,16,14,9,13,7,18]] ∧
    prefixPredecessors [1,2,16,14,9,13,7,18] = [] ∧
    prefixPredecessors [18,5,10,5,7,11,8,9] = [[9,2,15,2,3,15,13,14]] ∧
    prefixPredecessors [9,2,15,2,3,15,13,14] = [[4,11,7,1,1,17,16,6]] ∧
    prefixPredecessors [4,11,7,1,1,17,16,6] = [[2,5,13,10,0,8,18,2]] ∧
    prefixPredecessors [2,5,13,10,0,8,18,2] = [[1,2,16,14,9,13,18,10]] ∧
    prefixPredecessors [18,5,10,5,7,11,8,18] = [[9,2,15,2,3,15,13,18]] ∧
    prefixPredecessors [9,2,15,2,3,15,13,18] = [[4,11,7,1,1,17,16,8]] ∧
    prefixPredecessors [4,11,7,1,1,17,16,8] = [[2,5,13,10,0,8,18,3]] ∧
    prefixPredecessors [2,5,13,10,0,8,18,3] = [[1,2,16,14,9,13,18,11]] ∧
    prefixPredecessors [18,5,10,5,7,11,17,18] = [[9,2,15,2,3,15,18,8]] ∧
    prefixPredecessors [9,2,15,2,3,15,18,8] = [[4,11,7,1,1,17,18,13]] ∧
    prefixPredecessors [4,11,7,1,1,17,18,13] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,8,9] = [[9,2,15,2,8,1,4,4]] ∧
    prefixPredecessors [9,2,15,2,8,1,4,4] = [[4,11,7,1,4,0,12,1]] ∧
    prefixPredecessors [4,11,7,1,4,0,12,1] = [[2,5,13,10,1,10,5,10]] ∧
    prefixPredecessors [2,5,13,10,1,10,5,10] = [[1,2,16,14,10,4,12,14]] ∧
    prefixPredecessors [1,2,16,14,10,4,12,14] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,8,18] = [[9,2,15,2,8,1,4,9]] ∧
    prefixPredecessors [9,2,15,2,8,1,4,9] = [[4,11,7,1,4,0,12,4],[4,11,7,1,4,0,12,9]] ∧
    prefixPredecessors [4,11,7,1,4,0,12,4] = [[2,5,13,10,1,10,5,12]] ∧
    prefixPredecessors [2,5,13,10,1,10,5,12] = [[1,2,16,14,10,4,12,15]] ∧
    prefixPredecessors [1,2,16,14,10,4,12,15] = [] ∧
    prefixPredecessors [4,11,7,1,4,0,12,9] = [[2,5,13,10,1,10,5,9],[2,5,13,10,1,10,5,14]] ∧
    prefixPredecessors [2,5,13,10,1,10,5,9] = [[1,2,16,14,10,4,12,14]] ∧
    prefixPredecessors [2,5,13,10,1,10,5,14] = [[1,2,16,14,10,4,12,16]] ∧
    prefixPredecessors [1,2,16,14,10,4,12,16] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,17,18] = [] ∧
    prefixPredecessors [18,5,10,5,16,11,8,9] = [[9,2,15,2,8,5,14,4],[9,2,15,2,8,5,14,9]] := by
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
    prefixPredecessors [9,2,15,2,8,5,14,4] = [[4,11,7,1,4,2,17,1]] ∧
    prefixPredecessors [4,11,7,1,4,2,17,1] = [[2,5,13,10,1,11,8,0]] ∧
    prefixPredecessors [2,5,13,10,1,11,8,0] = [[1,2,16,14,10,5,4,0]] ∧
    prefixPredecessors [1,2,16,14,10,5,4,0] = [] ∧
    prefixPredecessors [9,2,15,2,8,5,14,9] = [[4,11,7,1,4,2,17,4],[4,11,7,1,4,2,17,9]] ∧
    prefixPredecessors [4,11,7,1,4,2,17,4] = [[2,5,13,10,1,11,8,2]] ∧
    prefixPredecessors [2,5,13,10,1,11,8,2] = [[1,2,16,14,10,5,4,1]] ∧
    prefixPredecessors [1,2,16,14,10,5,4,1] = [] ∧
    prefixPredecessors [4,11,7,1,4,2,17,9] = [[2,5,13,10,1,11,8,4],[13,7,0,1,12,9,7,2],[13,7,0,1,12,9,7,11],[13,7,0,10,12,9,7,2],[13,7,0,10,12,9,7,11],[13,16,0,1,12,9,7,2],[13,16,0,1,12,9,7,11],[13,16,0,10,12,9,7,2],[13,16,0,10,12,9,7,11],[13,16,9,10,12,9,7,2],[13,16,9,10,12,9,7,11]] ∧
    prefixPredecessors [2,5,13,10,1,11,8,4] = [[1,2,16,14,10,5,4,2]] ∧
    prefixPredecessors [1,2,16,14,10,5,4,2] = [] ∧
    prefixPredecessors [13,7,0,1,12,9,7,2] = [[6,13,9,10,5,9,13,10],[6,13,9,10,5,14,13,0]] ∧
    prefixPredecessors [6,13,9,10,5,9,13,10] = [[3,6,9,15,2,4,16,14],[3,6,14,14,12,4,6,15],[3,6,14,14,12,9,6,5]] ∧
    prefixPredecessors [3,6,9,15,2,4,16,14] = [[1,13,4,7,11,1,18,6],[1,13,9,7,1,2,8,7]] ∧
    prefixPredecessors [1,13,4,7,11,1,18,6] = [] ∧
    prefixPredecessors [1,13,9,7,1,2,8,7] = [] ∧
    prefixPredecessors [3,6,14,14,12,4,6,15] = [[1,13,6,17,5,12,2,17]] ∧
    prefixPredecessors [1,13,6,17,5,12,2,17] = [] ∧
    prefixPredecessors [3,6,14,14,12,9,6,5] = [[1,13,6,17,5,9,13,2],[1,13,6,17,5,14,12,12]] ∧
    prefixPredecessors [1,13,6,17,5,9,13,2] = [] ∧
    prefixPredecessors [1,13,6,17,5,14,12,12] = [] ∧
    prefixPredecessors [6,13,9,10,5,14,13,0] = [[3,6,9,15,2,7,6,10],[3,6,14,14,12,6,16,9]] ∧
    prefixPredecessors [3,6,9,15,2,7,6,10] = [[1,13,4,7,11,3,3,5],[1,13,9,7,1,3,13,4]] ∧
    prefixPredecessors [1,13,4,7,11,3,3,5] = [] ∧
    prefixPredecessors [1,13,9,7,1,3,13,4] = [] ∧
    prefixPredecessors [3,6,14,14,12,6,16,9] = [[1,13,6,17,5,13,7,9],[1,13,6,17,5,13,7,14]] ∧
    prefixPredecessors [1,13,6,17,5,13,7,9] = [] ∧
    prefixPredecessors [1,13,6,17,5,13,7,14] = [] ∧
    prefixPredecessors [13,7,0,1,12,9,7,11] = [[6,13,9,10,5,9,13,15],[6,13,9,10,5,14,13,5]] ∧
    prefixPredecessors [6,13,9,10,5,9,13,15] = [[3,6,9,15,2,4,16,17],[3,6,14,14,12,4,6,17],[3,6,14,14,12,9,6,7]] ∧
    prefixPredecessors [3,6,9,15,2,4,16,17] = [[1,13,4,7,11,1,18,8],[1,13,9,7,1,2,8,8]] ∧
    prefixPredecessors [1,13,4,7,11,1,18,8] = [] := by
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
    prefixPredecessors [1,13,9,7,1,2,8,8] = [] ∧
    prefixPredecessors [3,6,14,14,12,4,6,17] = [[1,13,6,17,5,12,2,18]] ∧
    prefixPredecessors [1,13,6,17,5,12,2,18] = [] ∧
    prefixPredecessors [3,6,14,14,12,9,6,7] = [[1,13,6,17,5,9,13,3],[1,13,6,17,5,14,12,13]] ∧
    prefixPredecessors [1,13,6,17,5,9,13,3] = [] ∧
    prefixPredecessors [1,13,6,17,5,14,12,13] = [] ∧
    prefixPredecessors [6,13,9,10,5,14,13,5] = [[3,6,9,15,2,7,6,12],[3,6,14,14,12,6,16,12]] ∧
    prefixPredecessors [3,6,9,15,2,7,6,12] = [[1,13,4,7,11,3,3,6],[1,13,9,7,1,3,13,5]] ∧
    prefixPredecessors [1,13,4,7,11,3,3,6] = [] ∧
    prefixPredecessors [1,13,9,7,1,3,13,5] = [] ∧
    prefixPredecessors [3,6,14,14,12,6,16,12] = [[1,13,6,17,5,13,7,16]] ∧
    prefixPredecessors [1,13,6,17,5,13,7,16] = [] ∧
    prefixPredecessors [13,7,0,10,12,9,7,2] = [[6,13,9,14,15,14,3,1]] ∧
    prefixPredecessors [6,13,9,14,15,14,3,1] = [[3,6,9,17,7,7,1,10],[3,6,14,16,17,6,11,10]] ∧
    prefixPredecessors [3,6,9,17,7,7,1,10] = [[1,13,4,8,13,13,0,5],[1,13,9,8,3,13,10,4]] ∧
    prefixPredecessors [1,13,4,8,13,13,0,5] = [] ∧
    prefixPredecessors [1,13,9,8,3,13,10,4] = [] ∧
    prefixPredecessors [3,6,14,16,17,6,11,10] = [[1,13,6,18,8,3,5,15]] ∧
    prefixPredecessors [1,13,6,18,8,3,5,15] = [] ∧
    prefixPredecessors [13,7,0,10,12,9,7,11] = [[6,13,9,14,15,14,3,5]] ∧
    prefixPredecessors [6,13,9,14,15,14,3,5] = [[3,6,9,17,7,7,1,12],[3,6,14,16,17,6,11,12]] ∧
    prefixPredecessors [3,6,9,17,7,7,1,12] = [[1,13,4,8,13,13,0,6],[1,13,9,8,3,13,10,5]] ∧
    prefixPredecessors [1,13,4,8,13,13,0,6] = [] ∧
    prefixPredecessors [1,13,9,8,3,13,10,5] = [] ∧
    prefixPredecessors [3,6,14,16,17,6,11,12] = [[1,13,6,18,8,3,5,16]] ∧
    prefixPredecessors [1,13,6,18,8,3,5,16] = [] ∧
    prefixPredecessors [13,16,0,1,12,9,7,2] = [] ∧
    prefixPredecessors [13,16,0,1,12,9,7,11] = [] ∧
    prefixPredecessors [13,16,0,10,12,9,7,2] = [] ∧
    prefixPredecessors [13,16,0,10,12,9,7,11] = [] ∧
    prefixPredecessors [13,16,9,10,12,9,7,2] = [[6,18,4,5,6,4,13,10],[6,18,9,4,16,4,3,11],[6,18,9,4,16,9,3,1]] ∧
    prefixPredecessors [6,18,4,5,6,4,13,10] = [[3,9,2,2,13,1,16,14]] := by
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
    prefixPredecessors [3,9,2,2,13,1,16,14] = [[1,9,11,0,16,10,7,17],[1,14,10,10,16,0,8,7]] ∧
    prefixPredecessors [1,9,11,0,16,10,7,17] = [] ∧
    prefixPredecessors [1,14,10,10,16,0,8,7] = [] ∧
    prefixPredecessors [6,18,9,4,16,4,3,11] = [[3,9,4,12,7,12,1,5]] ∧
    prefixPredecessors [3,9,4,12,7,12,1,5] = [[1,9,12,5,13,15,10,2],[1,14,11,15,13,5,10,12]] ∧
    prefixPredecessors [1,9,12,5,13,15,10,2] = [] ∧
    prefixPredecessors [1,14,11,15,13,5,10,12] = [] ∧
    prefixPredecessors [6,18,9,4,16,9,3,1] = [[3,9,4,12,7,9,11,10],[3,9,4,12,7,14,11,0]] ∧
    prefixPredecessors [3,9,4,12,7,9,11,10] = [[1,9,12,5,13,14,5,5],[1,14,11,15,13,4,5,15],[1,14,11,15,13,9,5,5]] ∧
    prefixPredecessors [1,9,12,5,13,14,5,5] = [] ∧
    prefixPredecessors [1,14,11,15,13,4,5,15] = [] ∧
    prefixPredecessors [1,14,11,15,13,9,5,5] = [] ∧
    prefixPredecessors [3,9,4,12,7,14,11,0] = [[1,14,11,15,13,6,15,9]] ∧
    prefixPredecessors [1,14,11,15,13,6,15,9] = [] ∧
    prefixPredecessors [13,16,9,10,12,9,7,11] = [[6,18,4,5,6,4,13,15],[6,18,9,4,16,4,3,15],[6,18,9,4,16,9,3,5]] ∧
    prefixPredecessors [6,18,4,5,6,4,13,15] = [[3,9,2,2,13,1,16,17]] ∧
    prefixPredecessors [3,9,2,2,13,1,16,17] = [[1,9,11,0,16,10,7,18],[1,14,10,10,16,0,8,8]] ∧
    prefixPredecessors [1,9,11,0,16,10,7,18] = [] ∧
    prefixPredecessors [1,14,10,10,16,0,8,8] = [] ∧
    prefixPredecessors [6,18,9,4,16,4,3,15] = [[3,9,4,12,7,12,1,7]] ∧
    prefixPredecessors [3,9,4,12,7,12,1,7] = [[1,9,12,5,13,15,10,3],[1,14,11,15,13,5,10,13]] ∧
    prefixPredecessors [1,9,12,5,13,15,10,3] = [] ∧
    prefixPredecessors [1,14,11,15,13,5,10,13] = [] ∧
    prefixPredecessors [6,18,9,4,16,9,3,5] = [[3,9,4,12,7,9,11,12],[3,9,4,12,7,14,11,2]] ∧
    prefixPredecessors [3,9,4,12,7,9,11,12] = [[1,9,12,5,13,14,5,6],[1,14,11,15,13,4,5,16],[1,14,11,15,13,9,5,6]] ∧
    prefixPredecessors [1,9,12,5,13,14,5,6] = [] ∧
    prefixPredecessors [1,14,11,15,13,4,5,16] = [] ∧
    prefixPredecessors [1,14,11,15,13,9,5,6] = [] ∧
    prefixPredecessors [3,9,4,12,7,14,11,2] = [[1,9,12,5,13,16,15,0],[1,14,11,15,13,6,15,10]] ∧
    prefixPredecessors [1,9,12,5,13,16,15,0] = [] ∧
    prefixPredecessors [1,14,11,15,13,6,15,10] = [] ∧
    prefixPredecessors [18,5,10,5,16,11,8,18] = [[9,2,15,2,8,5,14,8]] := by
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
    prefixPredecessors [9,2,15,2,8,5,14,8] = [[4,11,7,1,4,2,17,3]] ∧
    prefixPredecessors [4,11,7,1,4,2,17,3] = [[2,5,13,10,1,11,8,1]] ∧
    prefixPredecessors [2,5,13,10,1,11,8,1] = [[1,2,16,14,10,5,4,0]] ∧
    prefixPredecessors [18,5,10,5,16,11,17,18] = [[9,2,15,2,8,5,18,18]] ∧
    prefixPredecessors [9,2,15,2,8,5,18,18] = [] ∧
    prefixPredecessors [18,5,10,14,7,2,8,9] = [[9,2,15,6,13,10,13,14]] ∧
    prefixPredecessors [9,2,15,6,13,10,13,14] = [[4,11,7,3,6,15,6,7]] ∧
    prefixPredecessors [4,11,7,3,6,15,6,7] = [[2,5,13,11,2,17,12,13]] ∧
    prefixPredecessors [2,5,13,11,2,17,12,13] = [[1,2,16,15,0,18,15,16]] ∧
    prefixPredecessors [1,2,16,15,0,18,15,16] = [] ∧
    prefixPredecessors [18,5,10,14,7,2,8,18] = [[9,2,15,6,13,10,13,18]] ∧
    prefixPredecessors [9,2,15,6,13,10,13,18] = [[4,11,7,3,6,15,6,9]] ∧
    prefixPredecessors [4,11,7,3,6,15,6,9] = [[2,5,13,11,2,17,12,14]] ∧
    prefixPredecessors [2,5,13,11,2,17,12,14] = [[1,2,16,15,0,18,15,16]] ∧
    prefixPredecessors [18,5,10,14,7,2,17,18] = [[9,2,15,6,13,10,18,8]] ∧
    prefixPredecessors [9,2,15,6,13,10,18,8] = [[4,11,7,3,6,15,8,14]] ∧
    prefixPredecessors [18,5,10,14,7,11,8,9] = [[9,2,15,6,13,15,3,9],[9,2,15,6,13,15,3,14]] ∧
    prefixPredecessors [9,2,15,6,13,15,3,9] = [[4,11,7,3,6,17,11,4],[4,11,7,3,6,17,11,9]] ∧
    prefixPredecessors [4,11,7,3,6,17,11,9] = [[2,5,13,11,2,18,15,4],[2,5,13,11,2,18,15,9]] ∧
    prefixPredecessors [2,5,13,11,2,18,15,4] = [] ∧
    prefixPredecessors [2,5,13,11,2,18,15,9] = [] ∧
    prefixPredecessors [9,2,15,6,13,15,3,14] = [[4,11,7,3,6,17,11,6]] ∧
    prefixPredecessors [4,11,7,3,6,17,11,6] = [[2,5,13,11,2,18,15,2]] ∧
    prefixPredecessors [2,5,13,11,2,18,15,2] = [] ∧
    prefixPredecessors [18,5,10,14,7,11,8,18] = [] ∧
    prefixPredecessors [18,5,10,14,7,11,17,18] = [[9,2,15,6,13,15,8,9]] ∧
    prefixPredecessors [9,2,15,6,13,15,8,9] = [[4,11,7,3,6,17,13,14]] ∧
    prefixPredecessors [4,11,7,3,6,17,13,14] = [[2,5,13,11,2,18,16,6]] ∧
    prefixPredecessors [2,5,13,11,2,18,16,6] = [] ∧
    prefixPredecessors [18,5,10,14,16,2,8,9] = [[9,2,15,6,18,0,14,4],[9,2,15,6,18,0,14,9]] ∧
    prefixPredecessors [9,2,15,6,18,0,14,4] = [[4,11,7,3,9,0,7,2]] ∧
    prefixPredecessors [4,11,7,3,9,0,7,2] = [[2,5,13,11,4,0,3,11]] := by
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
    prefixPredecessors [2,5,13,11,4,0,3,11] = [[1,2,16,15,1,10,1,5]] ∧
    prefixPredecessors [1,2,16,15,1,10,1,5] = [] ∧
    prefixPredecessors [9,2,15,6,18,0,14,9] = [[4,11,7,3,9,0,7,4]] ∧
    prefixPredecessors [4,11,7,3,9,0,7,4] = [[2,5,13,11,4,0,3,12]] ∧
    prefixPredecessors [2,5,13,11,4,0,3,12] = [[1,2,16,15,1,10,1,6]] ∧
    prefixPredecessors [1,2,16,15,1,10,1,6] = [] ∧
    prefixPredecessors [18,5,10,14,16,2,8,18] = [[9,2,15,6,18,0,14,8]] ∧
    prefixPredecessors [9,2,15,6,18,0,14,8] = [[4,11,7,3,9,0,7,4]] ∧
    prefixPredecessors [18,5,10,14,16,2,17,18] = [[9,2,15,6,18,0,18,18]] ∧
    prefixPredecessors [9,2,15,6,18,0,18,18] = [[4,11,7,3,9,0,9,9]] ∧
    prefixPredecessors [4,11,7,3,9,0,9,9] = [[2,5,13,11,4,0,4,9],[2,5,13,11,4,0,4,14]] ∧
    prefixPredecessors [2,5,13,11,4,0,4,9] = [[1,2,16,15,1,10,1,9],[1,2,16,15,1,10,1,14]] ∧
    prefixPredecessors [1,2,16,15,1,10,1,9] = [] ∧
    prefixPredecessors [1,2,16,15,1,10,1,14] = [] ∧
    prefixPredecessors [2,5,13,11,4,0,4,14] = [[1,2,16,15,1,10,1,17]] ∧
    prefixPredecessors [1,2,16,15,1,10,1,17] = [] ∧
    prefixPredecessors [18,5,10,14,16,11,8,9] = [[9,2,15,6,18,5,4,4]] ∧
    prefixPredecessors [9,2,15,6,18,5,4,4] = [[4,11,7,3,9,2,12,1]] ∧
    prefixPredecessors [4,11,7,3,9,2,12,1] = [[2,5,13,11,4,1,6,0],[2,5,13,11,9,0,16,0]] ∧
    prefixPredecessors [2,5,13,11,4,1,6,0] = [[1,2,16,15,1,10,12,9]] ∧
    prefixPredecessors [1,2,16,15,1,10,12,9] = [] ∧
    prefixPredecessors [2,5,13,11,9,0,16,0] = [[1,2,16,15,4,0,8,0]] ∧
    prefixPredecessors [1,2,16,15,4,0,8,0] = [] ∧
    prefixPredecessors [18,5,10,14,16,11,8,18] = [[9,2,15,6,18,5,4,9]] ∧
    prefixPredecessors [9,2,15,6,18,5,4,9] = [[4,11,7,3,9,2,12,4],[4,11,7,3,9,2,12,9]] ∧
    prefixPredecessors [4,11,7,3,9,2,12,4] = [[2,5,13,11,4,1,6,2],[2,5,13,11,9,0,16,1]] ∧
    prefixPredecessors [2,5,13,11,4,1,6,2] = [[1,2,16,15,1,10,12,10]] ∧
    prefixPredecessors [1,2,16,15,1,10,12,10] = [] ∧
    prefixPredecessors [2,5,13,11,9,0,16,1] = [[1,2,16,15,4,0,8,0]] ∧
    prefixPredecessors [4,11,7,3,9,2,12,9] = [[2,5,13,11,4,1,6,4],[2,5,13,11,9,0,16,4],[2,5,13,11,9,0,16,9]] ∧
    prefixPredecessors [2,5,13,11,4,1,6,4] = [[1,2,16,15,1,10,12,11]] ∧
    prefixPredecessors [1,2,16,15,1,10,12,11] = [] := by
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
    prefixPredecessors [2,5,13,11,9,0,16,4] = [[1,2,16,15,4,0,8,2]] ∧
    prefixPredecessors [1,2,16,15,4,0,8,2] = [] ∧
    prefixPredecessors [2,5,13,11,9,0,16,9] = [[1,2,16,15,4,0,8,4]] ∧
    prefixPredecessors [1,2,16,15,4,0,8,4] = [] ∧
    prefixPredecessors [18,5,10,14,16,11,17,18] = [] ∧
    prefixPredecessors [18,14,1,5,7,2,8,9] = [[9,7,0,12,13,0,14,4],[9,7,0,12,13,0,14,9]] ∧
    prefixPredecessors [9,7,0,12,13,0,14,4] = [] ∧
    prefixPredecessors [9,7,0,12,13,0,14,9] = [] ∧
    prefixPredecessors [18,14,1,5,7,2,8,18] = [[9,7,0,12,13,0,14,8]] ∧
    prefixPredecessors [9,7,0,12,13,0,14,8] = [] ∧
    prefixPredecessors [18,14,1,5,7,2,17,18] = [[9,7,0,12,13,0,18,18]] ∧
    prefixPredecessors [9,7,0,12,13,0,18,18] = [] ∧
    prefixPredecessors [18,14,1,5,7,11,8,9] = [[9,7,0,12,13,5,4,4]] ∧
    prefixPredecessors [9,7,0,12,13,5,4,4] = [[4,13,9,15,16,2,2,2]] ∧
    prefixPredecessors [4,13,9,15,16,2,2,2] = [[2,6,9,17,17,10,10,10],[2,6,14,17,7,11,0,11]] ∧
    prefixPredecessors [2,6,9,17,17,10,10,10] = [[1,3,4,18,18,4,15,4]] ∧
    prefixPredecessors [2,6,14,17,7,11,0,11] = [] ∧
    prefixPredecessors [18,14,1,5,7,11,8,18] = [[9,7,0,12,13,5,4,9]] ∧
    prefixPredecessors [9,7,0,12,13,5,4,9] = [[4,13,9,15,16,2,2,4]] ∧
    prefixPredecessors [4,13,9,15,16,2,2,4] = [[2,6,9,17,17,10,10,11],[2,6,14,17,7,11,0,12]] ∧
    prefixPredecessors [2,6,9,17,17,10,10,11] = [[1,3,4,18,18,4,15,5]] ∧
    prefixPredecessors [1,3,4,18,18,4,15,5] = [] ∧
    prefixPredecessors [2,6,14,17,7,11,0,12] = [] ∧
    prefixPredecessors [18,14,1,5,7,11,17,18] = [] ∧
    prefixPredecessors [18,14,1,5,16,2,8,9] = [[9,7,0,12,17,10,13,14]] ∧
    prefixPredecessors [9,7,0,12,17,10,13,14] = [[4,13,9,15,18,4,16,16]] ∧
    prefixPredecessors [4,13,9,15,18,4,16,16] = [[2,6,9,17,18,11,17,17],[2,6,14,17,8,12,7,18]] ∧
    prefixPredecessors [2,6,9,17,18,11,17,17] = [[1,3,4,18,18,15,8,8]] ∧
    prefixPredecessors [2,6,14,17,8,12,7,18] = [[1,3,7,8,14,5,13,18]] ∧
    prefixPredecessors [18,14,1,5,16,2,8,18] = [[9,7,0,12,17,10,13,18]] ∧
    prefixPredecessors [9,7,0,12,17,10,13,18] = [[4,13,9,15,18,4,16,18]] ∧
    prefixPredecessors [4,13,9,15,18,4,16,18] = [[2,6,9,17,18,11,17,18]] := by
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
    prefixPredecessors [2,6,9,17,18,11,17,18] = [[1,3,4,18,18,15,8,9]] ∧
    prefixPredecessors [1,3,4,18,18,15,8,9] = [] ∧
    prefixPredecessors [18,14,1,5,16,2,17,18] = [[9,7,0,12,17,10,18,8]] ∧
    prefixPredecessors [9,7,0,12,17,10,18,8] = [] ∧
    prefixPredecessors [18,14,1,5,16,11,8,9] = [[9,7,0,12,17,15,3,9],[9,7,0,12,17,15,3,14]] ∧
    prefixPredecessors [9,7,0,12,17,15,3,9] = [[4,13,9,15,18,7,1,9],[4,13,9,15,18,7,1,14]] ∧
    prefixPredecessors [4,13,9,15,18,7,1,9] = [[2,6,9,17,18,13,0,4],[2,6,14,17,8,13,10,4],[2,6,14,17,8,13,10,9]] ∧
    prefixPredecessors [2,6,9,17,18,13,0,4] = [] ∧
    prefixPredecessors [2,6,14,17,8,13,10,4] = [[1,3,7,8,14,6,5,2]] ∧
    prefixPredecessors [1,3,7,8,14,6,5,2] = [] ∧
    prefixPredecessors [2,6,14,17,8,13,10,9] = [[1,3,7,8,14,6,5,4]] ∧
    prefixPredecessors [1,3,7,8,14,6,5,4] = [] ∧
    prefixPredecessors [4,13,9,15,18,7,1,14] = [[2,6,9,17,18,13,0,7],[2,6,14,17,8,13,10,6]] ∧
    prefixPredecessors [2,6,14,17,8,13,10,6] = [[1,3,7,8,14,6,5,3]] ∧
    prefixPredecessors [9,7,0,12,17,15,3,14] = [[4,13,9,15,18,7,1,17]] ∧
    prefixPredecessors [4,13,9,15,18,7,1,17] = [[2,6,9,17,18,13,0,8],[2,6,14,17,8,13,10,8]] ∧
    prefixPredecessors [2,6,9,17,18,13,0,8] = [] ∧
    prefixPredecessors [2,6,14,17,8,13,10,8] = [[1,3,7,8,14,6,5,4]] ∧
    prefixPredecessors [18,14,1,5,16,11,8,18] = [] ∧
    prefixPredecessors [18,14,1,5,16,11,17,18] = [[9,7,0,12,17,15,8,9]] ∧
    prefixPredecessors [9,7,0,12,17,15,8,9] = [[4,13,9,15,18,7,4,4]] ∧
    prefixPredecessors [4,13,9,15,18,7,4,4] = [[2,6,9,17,18,13,1,12],[2,6,14,17,8,13,11,11]] ∧
    prefixPredecessors [2,6,9,17,18,13,1,12] = [[1,3,4,18,18,16,0,6]] ∧
    prefixPredecessors [1,3,4,18,18,16,0,6] = [] ∧
    prefixPredecessors [2,6,14,17,8,13,11,11] = [[1,3,7,8,14,6,5,15]] ∧
    prefixPredecessors [18,14,1,14,7,2,8,9] = [[9,7,0,17,3,1,4,4]] ∧
    prefixPredecessors [9,7,0,17,3,1,4,4] = [[4,13,9,18,1,0,12,1]] ∧
    prefixPredecessors [4,13,9,18,1,0,12,1] = [] ∧
    prefixPredecessors [18,14,1,14,7,2,8,18] = [[9,7,0,17,3,1,4,9]] ∧
    prefixPredecessors [9,7,0,17,3,1,4,9] = [[4,13,9,18,1,0,12,4],[4,13,9,18,1,0,12,9]] ∧
    prefixPredecessors [4,13,9,18,1,0,12,4] = [] ∧
    prefixPredecessors [4,13,9,18,1,0,12,9] = [] := by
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
    prefixPredecessors [18,14,1,14,7,2,17,18] = [] ∧
    prefixPredecessors [18,14,1,14,7,11,8,9] = [[9,7,0,17,3,5,14,4],[9,7,0,17,3,5,14,9]] ∧
    prefixPredecessors [9,7,0,17,3,5,14,4] = [[4,13,9,18,1,2,17,1]] ∧
    prefixPredecessors [4,13,9,18,1,2,17,1] = [[2,6,14,18,10,0,18,10]] ∧
    prefixPredecessors [2,6,14,18,10,0,18,10] = [[1,3,7,9,5,0,9,5]] ∧
    prefixPredecessors [1,3,7,9,5,0,9,5] = [] ∧
    prefixPredecessors [9,7,0,17,3,5,14,9] = [[4,13,9,18,1,2,17,4],[4,13,9,18,1,2,17,9]] ∧
    prefixPredecessors [4,13,9,18,1,2,17,4] = [[2,6,14,18,10,0,18,11]] ∧
    prefixPredecessors [2,6,14,18,10,0,18,11] = [[1,3,7,9,5,0,9,5]] ∧
    prefixPredecessors [4,13,9,18,1,2,17,9] = [[2,6,14,18,10,0,18,14]] ∧
    prefixPredecessors [2,6,14,18,10,0,18,14] = [[1,3,7,9,5,0,9,7]] ∧
    prefixPredecessors [1,3,7,9,5,0,9,7] = [] ∧
    prefixPredecessors [18,14,1,14,7,11,8,18] = [[9,7,0,17,3,5,14,8]] ∧
    prefixPredecessors [9,7,0,17,3,5,14,8] = [[4,13,9,18,1,2,17,3]] ∧
    prefixPredecessors [4,13,9,18,1,2,17,3] = [[2,6,14,18,10,0,18,11]] ∧
    prefixPredecessors [18,14,1,14,7,11,17,18] = [[9,7,0,17,3,5,18,18]] ∧
    prefixPredecessors [9,7,0,17,3,5,18,18] = [] ∧
    prefixPredecessors [18,14,1,14,16,2,8,9] = [[9,7,0,17,7,11,3,9],[9,7,0,17,7,11,3,14]] ∧
    prefixPredecessors [9,7,0,17,7,11,3,9] = [[4,13,9,18,3,5,11,14]] ∧
    prefixPredecessors [9,7,0,17,7,11,3,14] = [[4,13,9,18,3,5,11,16]] ∧
    prefixPredecessors [4,13,9,18,3,5,11,16] = [[2,6,14,18,11,2,5,18]] ∧
    prefixPredecessors [2,6,14,18,11,2,5,18] = [[1,3,7,9,5,11,2,9]] ∧
    prefixPredecessors [1,3,7,9,5,11,2,9] = [[10,2,5,4,1,9,12,6],[10,2,5,4,1,9,12,15],[10,2,5,13,1,9,12,6],[10,2,5,13,1,9,12,15],[10,2,14,4,1,9,12,6],[10,2,14,4,1,9,12,15],[10,2,14,13,1,9,12,6],[10,2,14,13,1,9,12,15],[10,11,5,4,1,9,12,6],[10,11,5,4,1,9,12,15],[10,11,5,13,1,9,12,6],[10,11,5,13,1,9,12,15],[10,11,14,4,1,9,12,6],[10,11,14,4,1,9,12,15],[10,11,14,13,1,9,12,6],[10,11,14,13,1,9,12,15]] ∧
    prefixPredecessors [10,2,5,4,1,9,12,6] = [[5,1,2,12,0,4,16,2],[9,12,2,11,9,9,2,4],[9,12,2,11,9,9,2,13],[9,12,11,11,9,9,2,4],[9,12,11,11,9,9,2,13]] ∧
    prefixPredecessors [9,12,2,11,9,9,2,4] = [[4,16,0,15,14,4,1,2],[4,16,0,15,14,9,0,12],[18,12,9,1,8,1,1,3],[18,12,9,1,8,1,1,12],[18,12,9,1,8,1,10,3],[18,12,9,1,8,1,10,12],[18,12,9,1,8,10,1,3],[18,12,9,1,8,10,1,12],[18,12,9,1,8,10,10,3],[18,12,9,1,8,10,10,12],[18,12,9,1,17,1,1,3],[18,12,9,1,17,1,1,12],[18,12,9,1,17,1,10,3],[18,12,9,1,17,1,10,12],[18,12,9,1,17,10,1,3],[18,12,9,1,17,10,1,12],[18,12,9,1,17,10,10,3],[18,12,9,1,17,10,10,12]] ∧
    prefixPredecessors [4,16,0,15,14,4,1,2] = [[2,8,0,7,17,1,10,10]] ∧
    prefixPredecessors [4,16,0,15,14,9,0,12] = [[2,8,0,7,17,4,0,6]] ∧
    prefixPredecessors [2,8,0,7,17,4,0,6] = [[1,4,0,3,18,11,9,12]] ∧
    prefixPredecessors [18,12,9,1,8,1,1,3] = [[9,6,4,10,13,10,0,1]] ∧
    prefixPredecessors [18,12,9,1,8,1,1,12] = [[9,6,4,10,13,10,0,6]] ∧
    prefixPredecessors [9,6,4,10,13,10,0,6] = [[4,13,1,15,6,5,0,3]] ∧
    prefixPredecessors [18,12,9,1,8,1,10,3] = [[9,6,4,10,13,10,4,11]] := by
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

#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows03.rows_15

end Actual196CommonHeadEighteenThirdSavedRows03
