import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows05

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [1,2,16,1,10,4,15,2] = [] ∧
    prefixPredecessors [2,5,12,9,0,0,10,15] = [[1,2,16,4,0,0,5,7]] ∧
    prefixPredecessors [4,11,9,8,11,0,11,12] = [[2,5,9,14,5,0,5,16]] ∧
    prefixPredecessors [2,5,9,14,5,0,5,16] = [[1,2,9,17,2,0,2,18]] ∧
    prefixPredecessors [1,2,9,17,2,0,2,18] = [] ∧
    prefixPredecessors [9,2,14,17,12,1,13,5] = [[4,11,6,18,15,10,6,2]] ∧
    prefixPredecessors [4,11,6,18,15,10,6,2] = [[2,5,13,8,17,14,12,10],[13,16,9,8,7,3,12,9],[13,16,9,8,7,12,12,9],[13,16,9,8,16,3,12,9],[13,16,9,8,16,12,12,9]] ∧
    prefixPredecessors [2,5,13,8,17,14,12,10] = [[1,2,16,13,18,6,16,4],[11,3,9,18,8,6,6,4],[11,3,9,18,8,6,6,13],[11,3,9,18,8,6,15,4],[11,3,9,18,8,6,15,13],[11,3,9,18,8,15,6,4],[11,3,9,18,8,15,6,13],[11,3,9,18,8,15,15,4],[11,3,9,18,8,15,15,13],[11,3,9,18,17,6,6,4],[11,3,9,18,17,6,6,13],[11,3,9,18,17,6,15,4],[11,3,9,18,17,6,15,13],[11,3,9,18,17,15,6,4],[11,3,9,18,17,15,6,13],[11,3,9,18,17,15,15,4],[11,3,9,18,17,15,15,13]] ∧
    prefixPredecessors [11,3,9,18,8,6,6,4] = [[5,11,14,8,14,2,13,1]] ∧
    prefixPredecessors [11,3,9,18,8,6,6,13] = [[5,11,14,8,14,2,13,6]] ∧
    prefixPredecessors [5,11,14,8,14,2,13,6] = [[2,15,16,13,16,10,16,2]] ∧
    prefixPredecessors [11,3,9,18,8,6,15,4] = [[5,11,14,8,14,2,17,11]] ∧
    prefixPredecessors [11,3,9,18,8,6,15,13] = [[5,11,14,8,14,2,17,16]] ∧
    prefixPredecessors [5,11,14,8,14,2,17,16] = [[2,15,16,13,16,10,18,7]] ∧
    prefixPredecessors [11,3,9,18,8,15,6,4] = [[5,11,14,8,14,7,3,2]] ∧
    prefixPredecessors [5,11,14,8,14,7,3,2] = [[2,15,16,13,16,13,1,1]] ∧
    prefixPredecessors [2,15,16,13,16,13,1,1] = [[1,7,18,6,8,6,10,10]] ∧
    prefixPredecessors [1,7,18,6,8,6,10,10] = [] ∧
    prefixPredecessors [11,3,9,18,8,15,6,13] = [[5,11,14,8,14,7,3,6]] ∧
    prefixPredecessors [11,3,9,18,8,15,15,4] = [[5,11,14,8,14,7,7,12]] ∧
    prefixPredecessors [5,11,14,8,14,7,7,12] = [[2,15,16,13,16,13,3,6]] ∧
    prefixPredecessors [2,15,16,13,16,13,3,6] = [[1,7,18,6,8,6,11,12]] ∧
    prefixPredecessors [11,3,9,18,8,15,15,13] = [[5,11,14,8,14,7,7,16]] ∧
    prefixPredecessors [11,3,9,18,17,6,6,4] = [[5,11,14,8,18,12,12,11]] ∧
    prefixPredecessors [11,3,9,18,17,6,6,13] = [[5,11,14,8,18,12,12,16]] ∧
    prefixPredecessors [5,11,14,8,18,12,12,16] = [[2,15,16,13,18,15,15,17]] ∧
    prefixPredecessors [11,3,9,18,17,6,15,4] = [[5,11,14,8,18,12,17,1]] ∧
    prefixPredecessors [11,3,9,18,17,6,15,13] = [[5,11,14,8,18,12,17,6]] ∧
    prefixPredecessors [5,11,14,8,18,12,17,6] = [[2,15,16,13,18,15,18,2]] ∧
    prefixPredecessors [11,3,9,18,17,15,6,4] = [[5,11,14,8,18,17,2,12]] ∧
    prefixPredecessors [5,11,14,8,18,17,2,12] = [[2,15,16,13,18,18,0,16]] ∧
    prefixPredecessors [2,15,16,13,18,18,0,16] = [[1,7,18,6,9,9,0,8]] := by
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
    prefixPredecessors [1,7,18,6,9,9,0,8] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,6,13] = [[5,11,14,8,18,17,2,16]] ∧
    prefixPredecessors [11,3,9,18,17,15,15,4] = [[5,11,14,8,18,17,7,2]] ∧
    prefixPredecessors [5,11,14,8,18,17,7,2] = [[2,15,16,13,18,18,3,1]] ∧
    prefixPredecessors [2,15,16,13,18,18,3,1] = [[1,7,18,6,9,9,1,10]] ∧
    prefixPredecessors [11,3,9,18,17,15,15,13] = [[5,11,14,8,18,17,7,6]] ∧
    prefixPredecessors [13,16,9,8,7,3,12,9] = [[6,18,4,4,3,11,15,14],[6,18,9,3,13,11,5,9],[6,18,9,3,13,11,5,14]] ∧
    prefixPredecessors [6,18,4,4,3,11,15,14] = [[3,9,2,2,1,15,17,6]] ∧
    prefixPredecessors [3,9,2,2,1,15,17,6] = [[1,9,11,0,10,17,8,3],[1,14,10,10,10,7,8,13]] ∧
    prefixPredecessors [1,9,11,0,10,17,8,3] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,8,13] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,5,9] = [[3,9,4,11,16,5,2,9],[3,9,4,11,16,5,2,14]] ∧
    prefixPredecessors [3,9,4,11,16,5,2,9] = [[1,9,12,5,8,2,11,4],[1,9,12,5,8,2,11,9],[1,14,11,15,7,12,10,14]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,4] = [] ∧
    prefixPredecessors [1,9,12,5,8,2,11,9] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,10,14] = [] ∧
    prefixPredecessors [3,9,4,11,16,5,2,14] = [[1,9,12,5,8,2,11,6],[1,14,11,15,7,12,10,16]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,6] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,10,16] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,5,14] = [[3,9,4,11,16,5,2,17]] ∧
    prefixPredecessors [3,9,4,11,16,5,2,17] = [[1,9,12,5,8,2,11,8],[1,14,11,15,7,12,10,18]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,8] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,10,18] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,12,9] = [[6,18,4,4,3,16,5,9],[6,18,4,4,3,16,5,14],[6,18,9,3,13,15,15,14]] ∧
    prefixPredecessors [6,18,4,4,3,16,5,9] = [[3,9,2,2,1,18,2,4]] ∧
    prefixPredecessors [3,9,2,2,1,18,2,4] = [[1,9,11,0,10,18,10,11],[1,14,10,10,10,8,11,1]] ∧
    prefixPredecessors [1,9,11,0,10,18,10,11] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,1] = [] ∧
    prefixPredecessors [6,18,4,4,3,16,5,14] = [[3,9,2,2,1,18,2,7]] ∧
    prefixPredecessors [3,9,2,2,1,18,2,7] = [[1,9,11,0,10,18,10,13],[1,14,10,10,10,8,11,3]] ∧
    prefixPredecessors [1,9,11,0,10,18,10,13] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,3] = [] := by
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
    prefixPredecessors [6,18,9,3,13,15,15,14] = [[3,9,4,11,16,7,7,17]] ∧
    prefixPredecessors [3,9,4,11,16,7,7,17] = [[1,9,12,5,8,3,13,18],[1,14,11,15,7,13,13,8]] ∧
    prefixPredecessors [1,9,12,5,8,3,13,18] = [] ∧
    prefixPredecessors [1,14,11,15,7,13,13,8] = [] ∧
    prefixPredecessors [13,16,9,8,16,3,12,9] = [[6,18,4,4,8,1,16,4],[6,18,4,4,8,1,16,9],[6,18,9,3,18,1,6,4]] ∧
    prefixPredecessors [6,18,4,4,8,1,16,4] = [[3,9,2,2,4,0,18,1]] ∧
    prefixPredecessors [3,9,2,2,4,0,18,1] = [[1,14,10,10,11,9,18,10]] ∧
    prefixPredecessors [1,14,10,10,11,9,18,10] = [] ∧
    prefixPredecessors [6,18,4,4,8,1,16,9] = [[3,9,2,2,4,0,18,4],[3,9,2,2,4,0,18,9]] ∧
    prefixPredecessors [3,9,2,2,4,0,18,4] = [[1,14,10,10,11,9,18,11]] ∧
    prefixPredecessors [1,14,10,10,11,9,18,11] = [] ∧
    prefixPredecessors [3,9,2,2,4,0,18,9] = [[1,14,10,10,11,9,18,14]] ∧
    prefixPredecessors [1,14,10,10,11,9,18,14] = [] ∧
    prefixPredecessors [6,18,9,3,18,1,6,4] = [[3,9,4,11,18,10,2,12]] ∧
    prefixPredecessors [3,9,4,11,18,10,2,12] = [[1,9,12,5,9,5,1,6],[1,14,11,15,8,15,0,16]] ∧
    prefixPredecessors [1,9,12,5,9,5,1,6] = [] ∧
    prefixPredecessors [1,14,11,15,8,15,0,16] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,12,9] = [[6,18,4,4,8,6,6,4],[6,18,9,3,18,5,16,4],[6,18,9,3,18,5,16,9]] ∧
    prefixPredecessors [6,18,4,4,8,6,6,4] = [[3,9,2,2,4,3,3,2]] ∧
    prefixPredecessors [3,9,2,2,4,3,3,2] = [[1,9,11,0,12,1,1,11],[1,14,10,10,11,11,1,1]] ∧
    prefixPredecessors [1,9,11,0,12,1,1,11] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,1,1] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,16,4] = [[3,9,4,11,18,12,7,12]] ∧
    prefixPredecessors [3,9,4,11,18,12,7,12] = [[1,9,12,5,9,6,3,16],[1,14,11,15,8,16,3,6]] ∧
    prefixPredecessors [1,9,12,5,9,6,3,16] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,6] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,16,9] = [[3,9,4,11,18,12,7,9],[3,9,4,11,18,12,7,14]] ∧
    prefixPredecessors [3,9,4,11,18,12,7,9] = [[1,9,12,5,9,6,3,9],[1,9,12,5,9,6,3,14],[1,14,11,15,8,16,3,4]] ∧
    prefixPredecessors [1,9,12,5,9,6,3,9] = [] ∧
    prefixPredecessors [1,9,12,5,9,6,3,14] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,4] = [] ∧
    prefixPredecessors [3,9,4,11,18,12,7,14] = [[1,9,12,5,9,6,3,17],[1,14,11,15,8,16,3,7]] := by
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
    prefixPredecessors [1,9,12,5,9,6,3,17] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,7] = [] ∧
    prefixPredecessors [18,5,9,16,5,4,15,2] = [[9,2,9,18,2,2,7,11],[9,2,14,17,12,1,17,10]] ∧
    prefixPredecessors [9,2,9,18,2,2,7,11] = [[4,11,4,9,1,1,3,15],[4,11,9,8,11,0,13,15]] ∧
    prefixPredecessors [4,11,4,9,1,1,3,15] = [[2,5,12,4,0,10,11,7],[2,5,12,9,0,0,11,17]] ∧
    prefixPredecessors [2,5,12,4,0,10,11,7] = [[1,2,16,1,10,4,15,13]] ∧
    prefixPredecessors [1,2,16,1,10,4,15,13] = [] ∧
    prefixPredecessors [2,5,12,9,0,0,11,17] = [[1,2,16,4,0,0,5,18]] ∧
    prefixPredecessors [1,2,16,4,0,0,5,18] = [] ∧
    prefixPredecessors [4,11,9,8,11,0,13,15] = [[2,5,9,14,5,0,6,17]] ∧
    prefixPredecessors [2,5,9,14,5,0,6,17] = [[1,2,9,17,2,0,3,8]] ∧
    prefixPredecessors [1,2,9,17,2,0,3,8] = [] ∧
    prefixPredecessors [9,2,14,17,12,1,17,10] = [[4,11,6,18,15,10,8,5]] ∧
    prefixPredecessors [4,11,6,18,15,10,8,5] = [[2,5,13,8,17,14,13,12],[13,16,9,8,7,3,5,0],[13,16,9,8,7,3,14,0],[13,16,9,8,7,3,14,9],[13,16,9,8,7,12,5,0],[13,16,9,8,7,12,14,0],[13,16,9,8,7,12,14,9],[13,16,9,8,16,3,5,0],[13,16,9,8,16,3,14,0],[13,16,9,8,16,3,14,9],[13,16,9,8,16,12,5,0],[13,16,9,8,16,12,14,0],[13,16,9,8,16,12,14,9]] ∧
    prefixPredecessors [2,5,13,8,17,14,13,12] = [[1,2,16,13,18,6,16,15],[11,3,9,18,8,6,7,5],[11,3,9,18,8,6,7,14],[11,3,9,18,8,6,16,5],[11,3,9,18,8,6,16,14],[11,3,9,18,8,15,7,5],[11,3,9,18,8,15,7,14],[11,3,9,18,8,15,16,5],[11,3,9,18,8,15,16,14],[11,3,9,18,17,6,7,5],[11,3,9,18,17,6,7,14],[11,3,9,18,17,6,16,5],[11,3,9,18,17,6,16,14],[11,3,9,18,17,15,7,5],[11,3,9,18,17,15,7,14],[11,3,9,18,17,15,16,5],[11,3,9,18,17,15,16,14]] ∧
    prefixPredecessors [1,2,16,13,18,6,16,15] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,7,5] = [[5,11,14,8,14,2,13,12]] ∧
    prefixPredecessors [5,11,14,8,14,2,13,12] = [[2,15,16,13,16,10,16,5]] ∧
    prefixPredecessors [2,15,16,13,16,10,16,5] = [[1,7,18,6,8,5,8,2]] ∧
    prefixPredecessors [1,7,18,6,8,5,8,2] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,7,14] = [[5,11,14,8,14,2,13,16]] ∧
    prefixPredecessors [5,11,14,8,14,2,13,16] = [[2,15,16,13,16,10,16,7]] ∧
    prefixPredecessors [2,15,16,13,16,10,16,7] = [[1,7,18,6,8,5,8,3]] ∧
    prefixPredecessors [1,7,18,6,8,5,8,3] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,16,5] = [[5,11,14,8,14,2,18,2]] ∧
    prefixPredecessors [5,11,14,8,14,2,18,2] = [[2,15,16,13,16,10,18,10]] ∧
    prefixPredecessors [2,15,16,13,16,10,18,10] = [[1,7,18,6,8,5,9,5]] ∧
    prefixPredecessors [1,7,18,6,8,5,9,5] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,16,14] = [[5,11,14,8,14,2,18,6]] ∧
    prefixPredecessors [5,11,14,8,14,2,18,6] = [[2,15,16,13,16,10,18,12]] ∧
    prefixPredecessors [2,15,16,13,16,10,18,12] = [[1,7,18,6,8,5,9,6]] ∧
    prefixPredecessors [1,7,18,6,8,5,9,6] = [] := by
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
    prefixPredecessors [11,3,9,18,8,15,7,5] = [[5,11,14,8,14,7,3,12]] ∧
    prefixPredecessors [5,11,14,8,14,7,3,12] = [[2,15,16,13,16,13,1,6]] ∧
    prefixPredecessors [2,15,16,13,16,13,1,6] = [[1,7,18,6,8,6,10,12]] ∧
    prefixPredecessors [1,7,18,6,8,6,10,12] = [] ∧
    prefixPredecessors [11,3,9,18,8,15,7,14] = [[5,11,14,8,14,7,3,17]] ∧
    prefixPredecessors [5,11,14,8,14,7,3,17] = [[2,15,16,13,16,13,1,8]] ∧
    prefixPredecessors [2,15,16,13,16,13,1,8] = [[1,7,18,6,8,6,10,13]] ∧
    prefixPredecessors [1,7,18,6,8,6,10,13] = [] ∧
    prefixPredecessors [11,3,9,18,8,15,16,5] = [[5,11,14,8,14,7,8,2]] ∧
    prefixPredecessors [5,11,14,8,14,7,8,2] = [[2,15,16,13,16,13,3,11]] ∧
    prefixPredecessors [2,15,16,13,16,13,3,11] = [[1,7,18,6,8,6,11,15]] ∧
    prefixPredecessors [1,7,18,6,8,6,11,15] = [] ∧
    prefixPredecessors [11,3,9,18,8,15,16,14] = [[5,11,14,8,14,7,8,7]] ∧
    prefixPredecessors [5,11,14,8,14,7,8,7] = [[2,15,16,13,16,13,3,13]] ∧
    prefixPredecessors [2,15,16,13,16,13,3,13] = [[1,7,18,6,8,6,11,16]] ∧
    prefixPredecessors [1,7,18,6,8,6,11,16] = [] ∧
    prefixPredecessors [11,3,9,18,17,6,7,5] = [[5,11,14,8,18,12,13,2]] ∧
    prefixPredecessors [5,11,14,8,18,12,13,2] = [[2,15,16,13,18,15,16,0]] ∧
    prefixPredecessors [2,15,16,13,18,15,16,0] = [] ∧
    prefixPredecessors [11,3,9,18,17,6,7,14] = [[5,11,14,8,18,12,13,6]] ∧
    prefixPredecessors [5,11,14,8,18,12,13,6] = [[2,15,16,13,18,15,16,2]] ∧
    prefixPredecessors [2,15,16,13,18,15,16,2] = [[1,7,18,6,9,7,18,0]] ∧
    prefixPredecessors [1,7,18,6,9,7,18,0] = [] ∧
    prefixPredecessors [11,3,9,18,17,6,16,5] = [[5,11,14,8,18,12,17,12]] ∧
    prefixPredecessors [5,11,14,8,18,12,17,12] = [[2,15,16,13,18,15,18,5]] ∧
    prefixPredecessors [2,15,16,13,18,15,18,5] = [] ∧
    prefixPredecessors [11,3,9,18,17,6,16,14] = [[5,11,14,8,18,12,17,16]] ∧
    prefixPredecessors [5,11,14,8,18,12,17,16] = [[2,15,16,13,18,15,18,7]] ∧
    prefixPredecessors [2,15,16,13,18,15,18,7] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,7,5] = [[5,11,14,8,18,17,3,2]] ∧
    prefixPredecessors [5,11,14,8,18,17,3,2] = [[2,15,16,13,18,18,1,1]] ∧
    prefixPredecessors [2,15,16,13,18,18,1,1] = [[1,7,18,6,9,9,0,10]] := by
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
    prefixPredecessors [1,7,18,6,9,9,0,10] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,7,14] = [[5,11,14,8,18,17,3,7]] ∧
    prefixPredecessors [5,11,14,8,18,17,3,7] = [[2,15,16,13,18,18,1,3]] ∧
    prefixPredecessors [2,15,16,13,18,18,1,3] = [[1,7,18,6,9,9,0,11]] ∧
    prefixPredecessors [1,7,18,6,9,9,0,11] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,16,5] = [[5,11,14,8,18,17,7,12]] ∧
    prefixPredecessors [5,11,14,8,18,17,7,12] = [[2,15,16,13,18,18,3,6]] ∧
    prefixPredecessors [2,15,16,13,18,18,3,6] = [[1,7,18,6,9,9,1,13]] ∧
    prefixPredecessors [1,7,18,6,9,9,1,13] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,16,14] = [[5,11,14,8,18,17,7,17]] ∧
    prefixPredecessors [5,11,14,8,18,17,7,17] = [[2,15,16,13,18,18,3,8]] ∧
    prefixPredecessors [2,15,16,13,18,18,3,8] = [[1,7,18,6,9,9,1,14]] ∧
    prefixPredecessors [1,7,18,6,9,9,1,14] = [] ∧
    prefixPredecessors [13,16,9,8,7,3,5,0] = [[6,18,9,3,13,11,2,0]] ∧
    prefixPredecessors [6,18,9,3,13,11,2,0] = [[3,9,4,11,16,5,1,0]] ∧
    prefixPredecessors [3,9,4,11,16,5,1,0] = [[1,9,12,5,8,2,10,9]] ∧
    prefixPredecessors [1,9,12,5,8,2,10,9] = [] ∧
    prefixPredecessors [13,16,9,8,7,3,14,0] = [[6,18,4,4,3,11,16,9],[6,18,9,3,13,11,6,10]] ∧
    prefixPredecessors [6,18,4,4,3,11,16,9] = [[3,9,2,2,1,15,17,14]] ∧
    prefixPredecessors [3,9,2,2,1,15,17,14] = [[1,9,11,0,10,17,8,7],[1,14,10,10,10,7,8,17]] ∧
    prefixPredecessors [1,9,11,0,10,17,8,7] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,8,17] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,6,10] = [[3,9,4,11,16,5,3,5]] ∧
    prefixPredecessors [3,9,4,11,16,5,3,5] = [[1,9,12,5,8,2,11,12],[1,14,11,15,7,12,11,2]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,12] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,11,2] = [] ∧
    prefixPredecessors [13,16,9,8,7,3,14,9] = [[6,18,4,4,3,11,16,14],[6,18,9,3,13,11,6,9],[6,18,9,3,13,11,6,14]] ∧
    prefixPredecessors [6,18,4,4,3,11,16,14] = [[3,9,2,2,1,15,17,16]] ∧
    prefixPredecessors [3,9,2,2,1,15,17,16] = [[1,9,11,0,10,17,8,8],[1,14,10,10,10,7,8,18]] ∧
    prefixPredecessors [1,9,11,0,10,17,8,8] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,8,18] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,6,9] = [[3,9,4,11,16,5,3,4]] := by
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
    prefixPredecessors [3,9,4,11,16,5,3,4] = [[1,9,12,5,8,2,11,11],[1,14,11,15,7,12,11,1]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,11] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,11,1] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,6,14] = [[3,9,4,11,16,5,3,7]] ∧
    prefixPredecessors [3,9,4,11,16,5,3,7] = [[1,9,12,5,8,2,11,13],[1,14,11,15,7,12,11,3]] ∧
    prefixPredecessors [1,9,12,5,8,2,11,13] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,11,3] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,5,0] = [[6,18,4,4,3,16,2,0]] ∧
    prefixPredecessors [6,18,4,4,3,16,2,0] = [[3,9,2,2,1,18,0,10]] ∧
    prefixPredecessors [3,9,2,2,1,18,0,10] = [[1,9,11,0,10,18,9,14],[1,14,10,10,10,8,10,4]] ∧
    prefixPredecessors [1,9,11,0,10,18,9,14] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,10,4] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,14,0] = [[6,18,4,4,3,16,6,10],[6,18,9,3,13,15,16,9]] ∧
    prefixPredecessors [6,18,4,4,3,16,6,10] = [[3,9,2,2,1,18,2,15]] ∧
    prefixPredecessors [3,9,2,2,1,18,2,15] = [[1,9,11,0,10,18,10,17],[1,14,10,10,10,8,11,7]] ∧
    prefixPredecessors [1,9,11,0,10,18,10,17] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,7] = [] ∧
    prefixPredecessors [6,18,9,3,13,15,16,9] = [[3,9,4,11,16,7,8,4]] ∧
    prefixPredecessors [3,9,4,11,16,7,8,4] = [[1,9,12,5,8,3,14,1],[1,14,11,15,7,13,13,11]] ∧
    prefixPredecessors [1,9,12,5,8,3,14,1] = [] ∧
    prefixPredecessors [1,14,11,15,7,13,13,11] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,14,9] = [[6,18,4,4,3,16,6,9],[6,18,4,4,3,16,6,14],[6,18,9,3,13,15,16,14]] ∧
    prefixPredecessors [6,18,4,4,3,16,6,9] = [[3,9,2,2,1,18,2,9],[3,9,2,2,1,18,2,14]] ∧
    prefixPredecessors [3,9,2,2,1,18,2,9] = [[1,9,11,0,10,18,10,14],[1,14,10,10,10,8,11,4],[1,14,10,10,10,8,11,9]] ∧
    prefixPredecessors [1,9,11,0,10,18,10,14] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,4] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,9] = [] ∧
    prefixPredecessors [3,9,2,2,1,18,2,14] = [[1,9,11,0,10,18,10,16],[1,14,10,10,10,8,11,6]] ∧
    prefixPredecessors [1,9,11,0,10,18,10,16] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,6] = [] ∧
    prefixPredecessors [6,18,4,4,3,16,6,14] = [[3,9,2,2,1,18,2,17]] ∧
    prefixPredecessors [3,9,2,2,1,18,2,17] = [[1,9,11,0,10,18,10,18],[1,14,10,10,10,8,11,8]] := by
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
    prefixPredecessors [1,9,11,0,10,18,10,18] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,11,8] = [] ∧
    prefixPredecessors [6,18,9,3,13,15,16,14] = [[3,9,4,11,16,7,8,7]] ∧
    prefixPredecessors [3,9,4,11,16,7,8,7] = [[1,9,12,5,8,3,14,3],[1,14,11,15,7,13,13,13]] ∧
    prefixPredecessors [1,9,12,5,8,3,14,3] = [] ∧
    prefixPredecessors [1,14,11,15,7,13,13,13] = [] ∧
    prefixPredecessors [13,16,9,8,16,3,5,0] = [[6,18,4,4,8,1,12,9],[6,18,9,3,18,1,2,10]] ∧
    prefixPredecessors [6,18,4,4,8,1,12,9] = [[3,9,2,2,4,0,16,4],[3,9,2,2,4,0,16,9]] ∧
    prefixPredecessors [3,9,2,2,4,0,16,4] = [[1,14,10,10,11,9,17,11]] ∧
    prefixPredecessors [1,14,10,10,11,9,17,11] = [] ∧
    prefixPredecessors [3,9,2,2,4,0,16,9] = [[1,14,10,10,11,9,17,14]] ∧
    prefixPredecessors [1,14,10,10,11,9,17,14] = [] ∧
    prefixPredecessors [6,18,9,3,18,1,2,10] = [[3,9,4,11,18,10,0,15]] ∧
    prefixPredecessors [3,9,4,11,18,10,0,15] = [[1,9,12,5,9,5,0,7]] ∧
    prefixPredecessors [1,9,12,5,9,5,0,7] = [] ∧
    prefixPredecessors [13,16,9,8,16,3,14,0] = [[6,18,9,3,18,1,7,0]] ∧
    prefixPredecessors [6,18,9,3,18,1,7,0] = [[3,9,4,11,18,10,3,0]] ∧
    prefixPredecessors [3,9,4,11,18,10,3,0] = [[1,9,12,5,9,5,1,10],[1,14,11,15,8,15,1,0]] ∧
    prefixPredecessors [1,9,12,5,9,5,1,10] = [] ∧
    prefixPredecessors [1,14,11,15,8,15,1,0] = [] ∧
    prefixPredecessors [13,16,9,8,16,3,14,9] = [[6,18,4,4,8,1,17,4],[6,18,4,4,8,1,17,9],[6,18,9,3,18,1,7,4]] ∧
    prefixPredecessors [6,18,4,4,8,1,17,4] = [[3,9,2,2,4,0,18,11]] ∧
    prefixPredecessors [3,9,2,2,4,0,18,11] = [[1,14,10,10,11,9,18,15]] ∧
    prefixPredecessors [1,14,10,10,11,9,18,15] = [] ∧
    prefixPredecessors [6,18,4,4,8,1,17,9] = [[3,9,2,2,4,0,18,14]] ∧
    prefixPredecessors [3,9,2,2,4,0,18,14] = [[1,14,10,10,11,9,18,16]] ∧
    prefixPredecessors [1,14,10,10,11,9,18,16] = [] ∧
    prefixPredecessors [6,18,9,3,18,1,7,4] = [[3,9,4,11,18,10,3,2]] ∧
    prefixPredecessors [3,9,4,11,18,10,3,2] = [[1,9,12,5,9,5,1,11],[1,14,11,15,8,15,1,1]] ∧
    prefixPredecessors [1,9,12,5,9,5,1,11] = [] ∧
    prefixPredecessors [1,14,11,15,8,15,1,1] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,5,0] = [[6,18,4,4,8,6,2,10],[6,18,9,3,18,5,12,9]] := by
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
    prefixPredecessors [6,18,4,4,8,6,2,10] = [[3,9,2,2,4,3,1,5]] ∧
    prefixPredecessors [3,9,2,2,4,3,1,5] = [[1,9,11,0,12,1,0,12],[1,14,10,10,11,11,0,2]] ∧
    prefixPredecessors [1,9,11,0,12,1,0,12] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,0,2] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,12,9] = [[3,9,4,11,18,12,5,9],[3,9,4,11,18,12,5,14]] ∧
    prefixPredecessors [3,9,4,11,18,12,5,9] = [[1,9,12,5,9,6,2,9],[1,9,12,5,9,6,2,14],[1,14,11,15,8,16,2,4]] ∧
    prefixPredecessors [1,9,12,5,9,6,2,9] = [] ∧
    prefixPredecessors [1,9,12,5,9,6,2,14] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,2,4] = [] ∧
    prefixPredecessors [3,9,4,11,18,12,5,14] = [[1,9,12,5,9,6,2,17],[1,14,11,15,8,16,2,7]] ∧
    prefixPredecessors [1,9,12,5,9,6,2,17] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,2,7] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,14,0] = [[6,18,4,4,8,6,7,0]] ∧
    prefixPredecessors [6,18,4,4,8,6,7,0] = [[3,9,2,2,4,3,3,10]] ∧
    prefixPredecessors [3,9,2,2,4,3,3,10] = [[1,9,11,0,12,1,1,15],[1,14,10,10,11,11,1,5]] ∧
    prefixPredecessors [1,9,11,0,12,1,1,15] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,1,5] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,14,9] = [[6,18,4,4,8,6,7,4],[6,18,9,3,18,5,17,4],[6,18,9,3,18,5,17,9]] ∧
    prefixPredecessors [6,18,4,4,8,6,7,4] = [[3,9,2,2,4,3,3,12]] ∧
    prefixPredecessors [3,9,2,2,4,3,3,12] = [[1,9,11,0,12,1,1,16],[1,14,10,10,11,11,1,6]] ∧
    prefixPredecessors [1,9,11,0,12,1,1,16] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,1,6] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,17,4] = [[3,9,4,11,18,12,8,2]] ∧
    prefixPredecessors [3,9,4,11,18,12,8,2] = [[1,9,12,5,9,6,4,1],[1,14,11,15,8,16,3,11]] ∧
    prefixPredecessors [1,9,12,5,9,6,4,1] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,11] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,17,9] = [[3,9,4,11,18,12,8,4]] ∧
    prefixPredecessors [3,9,4,11,18,12,8,4] = [[1,9,12,5,9,6,4,2],[1,14,11,15,8,16,3,12]] ∧
    prefixPredecessors [1,9,12,5,9,6,4,2] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,12] = [] ∧
    prefixPredecessors [18,5,9,16,5,4,15,11] = [[9,2,9,18,2,2,7,15],[9,2,14,17,12,1,17,15]] ∧
    prefixPredecessors [9,2,9,18,2,2,7,15] = [[4,11,4,9,1,1,3,17],[4,11,9,8,11,0,13,17]] := by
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
    prefixPredecessors [4,11,4,9,1,1,3,17] = [[2,5,12,4,0,10,11,8],[2,5,12,9,0,0,11,18]] ∧
    prefixPredecessors [2,5,12,4,0,10,11,8] = [[1,2,16,1,10,4,15,13]] ∧
    prefixPredecessors [2,5,12,9,0,0,11,18] = [] ∧
    prefixPredecessors [4,11,9,8,11,0,13,17] = [[2,5,9,14,5,0,6,18]] ∧
    prefixPredecessors [2,5,9,14,5,0,6,18] = [[1,2,9,17,2,0,3,9]] ∧
    prefixPredecessors [1,2,9,17,2,0,3,9] = [] ∧
    prefixPredecessors [9,2,14,17,12,1,17,15] = [[4,11,6,18,15,10,8,7]] ∧
    prefixPredecessors [4,11,6,18,15,10,8,7] = [[2,5,13,8,17,14,13,13],[13,16,9,8,7,3,5,2],[13,16,9,8,7,3,5,11],[13,16,9,8,7,3,14,2],[13,16,9,8,7,3,14,11],[13,16,9,8,7,12,5,2],[13,16,9,8,7,12,5,11],[13,16,9,8,7,12,14,2],[13,16,9,8,7,12,14,11],[13,16,9,8,16,3,5,2],[13,16,9,8,16,3,5,11],[13,16,9,8,16,3,14,2],[13,16,9,8,16,3,14,11],[13,16,9,8,16,12,5,2],[13,16,9,8,16,12,5,11],[13,16,9,8,16,12,14,2],[13,16,9,8,16,12,14,11]] ∧
    prefixPredecessors [2,5,13,8,17,14,13,13] = [[1,2,16,13,18,6,16,16],[11,3,9,18,8,6,7,6],[11,3,9,18,8,6,7,15],[11,3,9,18,8,6,16,6],[11,3,9,18,8,6,16,15],[11,3,9,18,8,15,7,6],[11,3,9,18,8,15,7,15],[11,3,9,18,8,15,16,6],[11,3,9,18,8,15,16,15],[11,3,9,18,17,6,7,6],[11,3,9,18,17,6,7,15],[11,3,9,18,17,6,16,6],[11,3,9,18,17,6,16,15],[11,3,9,18,17,15,7,6],[11,3,9,18,17,15,7,15],[11,3,9,18,17,15,16,6],[11,3,9,18,17,15,16,15]] ∧
    prefixPredecessors [1,2,16,13,18,6,16,16] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,7,6] = [[5,11,14,8,14,2,13,12]] ∧
    prefixPredecessors [11,3,9,18,8,6,7,15] = [[5,11,14,8,14,2,13,17]] ∧
    prefixPredecessors [5,11,14,8,14,2,13,17] = [[2,15,16,13,16,10,16,8]] ∧
    prefixPredecessors [2,15,16,13,16,10,16,8] = [[1,7,18,6,8,5,8,4]] ∧
    prefixPredecessors [1,7,18,6,8,5,8,4] = [] ∧
    prefixPredecessors [11,3,9,18,8,6,16,6] = [[5,11,14,8,14,2,18,2]] ∧
    prefixPredecessors [11,3,9,18,8,6,16,15] = [[5,11,14,8,14,2,18,7]] ∧
    prefixPredecessors [5,11,14,8,14,2,18,7] = [[2,15,16,13,16,10,18,13]] ∧
    prefixPredecessors [2,15,16,13,16,10,18,13] = [[1,7,18,6,8,5,9,6]] ∧
    prefixPredecessors [11,3,9,18,8,15,7,6] = [[5,11,14,8,14,7,3,13]] ∧
    prefixPredecessors [5,11,14,8,14,7,3,13] = [[2,15,16,13,16,13,1,6]] ∧
    prefixPredecessors [11,3,9,18,8,15,7,15] = [[5,11,14,8,14,7,3,17]] ∧
    prefixPredecessors [11,3,9,18,8,15,16,6] = [[5,11,14,8,14,7,8,3]] ∧
    prefixPredecessors [5,11,14,8,14,7,8,3] = [[2,15,16,13,16,13,3,11]] ∧
    prefixPredecessors [11,3,9,18,8,15,16,15] = [[5,11,14,8,14,7,8,7]] ∧
    prefixPredecessors [11,3,9,18,17,6,7,6] = [[5,11,14,8,18,12,13,2]] ∧
    prefixPredecessors [11,3,9,18,17,6,7,15] = [[5,11,14,8,18,12,13,7]] ∧
    prefixPredecessors [5,11,14,8,18,12,13,7] = [[2,15,16,13,18,15,16,3]] ∧
    prefixPredecessors [2,15,16,13,18,15,16,3] = [[1,7,18,6,9,7,18,1]] ∧
    prefixPredecessors [1,7,18,6,9,7,18,1] = [] ∧
    prefixPredecessors [11,3,9,18,17,6,16,6] = [[5,11,14,8,18,12,17,12]] ∧
    prefixPredecessors [11,3,9,18,17,6,16,15] = [[5,11,14,8,18,12,17,17]] := by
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
    prefixPredecessors [5,11,14,8,18,12,17,17] = [[2,15,16,13,18,15,18,8]] ∧
    prefixPredecessors [2,15,16,13,18,15,18,8] = [] ∧
    prefixPredecessors [11,3,9,18,17,15,7,6] = [[5,11,14,8,18,17,3,3]] ∧
    prefixPredecessors [5,11,14,8,18,17,3,3] = [[2,15,16,13,18,18,1,1]] ∧
    prefixPredecessors [11,3,9,18,17,15,7,15] = [[5,11,14,8,18,17,3,7]] ∧
    prefixPredecessors [11,3,9,18,17,15,16,6] = [[5,11,14,8,18,17,7,13]] ∧
    prefixPredecessors [5,11,14,8,18,17,7,13] = [[2,15,16,13,18,18,3,6]] ∧
    prefixPredecessors [11,3,9,18,17,15,16,15] = [[5,11,14,8,18,17,7,17]] ∧
    prefixPredecessors [13,16,9,8,7,3,5,2] = [[6,18,4,4,3,11,12,0],[6,18,9,3,13,11,2,1]] ∧
    prefixPredecessors [6,18,4,4,3,11,12,0] = [[3,9,2,2,1,15,15,9]] ∧
    prefixPredecessors [3,9,2,2,1,15,15,9] = [[1,9,11,0,10,17,7,4],[1,14,10,10,10,7,7,9],[1,14,10,10,10,7,7,14]] ∧
    prefixPredecessors [1,9,11,0,10,17,7,4] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,7,9] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,7,14] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,2,1] = [[3,9,4,11,16,5,1,0]] ∧
    prefixPredecessors [13,16,9,8,7,3,5,11] = [[6,18,4,4,3,11,12,5],[6,18,9,3,13,11,2,5]] ∧
    prefixPredecessors [6,18,4,4,3,11,12,5] = [[3,9,2,2,1,15,15,12]] ∧
    prefixPredecessors [3,9,2,2,1,15,15,12] = [[1,9,11,0,10,17,7,6],[1,14,10,10,10,7,7,16]] ∧
    prefixPredecessors [1,9,11,0,10,17,7,6] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,7,16] = [] ∧
    prefixPredecessors [6,18,9,3,13,11,2,5] = [[3,9,4,11,16,5,1,2]] ∧
    prefixPredecessors [3,9,4,11,16,5,1,2] = [[1,9,12,5,8,2,10,10],[1,14,11,15,7,12,10,0]] ∧
    prefixPredecessors [1,9,12,5,8,2,10,10] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,10,0] = [] ∧
    prefixPredecessors [13,16,9,8,7,3,14,2] = [[6,18,4,4,3,11,16,10],[6,18,9,3,13,11,6,11]] ∧
    prefixPredecessors [6,18,4,4,3,11,16,10] = [[3,9,2,2,1,15,17,14]] ∧
    prefixPredecessors [6,18,9,3,13,11,6,11] = [[3,9,4,11,16,5,3,5]] ∧
    prefixPredecessors [13,16,9,8,7,3,14,11] = [[6,18,4,4,3,11,16,15],[6,18,9,3,13,11,6,15]] ∧
    prefixPredecessors [6,18,4,4,3,11,16,15] = [[3,9,2,2,1,15,17,17]] ∧
    prefixPredecessors [3,9,2,2,1,15,17,17] = [[1,9,11,0,10,17,8,8],[1,14,10,10,10,7,8,18]] ∧
    prefixPredecessors [6,18,9,3,13,11,6,15] = [[3,9,4,11,16,5,3,7]] ∧
    prefixPredecessors [13,16,9,8,7,12,5,2] = [[6,18,4,4,3,16,2,1],[6,18,9,3,13,15,12,0]] := by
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
    prefixPredecessors [6,18,4,4,3,16,2,1] = [[3,9,2,2,1,18,0,10]] ∧
    prefixPredecessors [6,18,9,3,13,15,12,0] = [[3,9,4,11,16,7,6,0]] ∧
    prefixPredecessors [3,9,4,11,16,7,6,0] = [[1,14,11,15,7,13,12,9]] ∧
    prefixPredecessors [1,14,11,15,7,13,12,9] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,5,11] = [[6,18,4,4,3,16,2,5],[6,18,9,3,13,15,12,5]] ∧
    prefixPredecessors [6,18,4,4,3,16,2,5] = [[3,9,2,2,1,18,0,12]] ∧
    prefixPredecessors [3,9,2,2,1,18,0,12] = [[1,9,11,0,10,18,9,15],[1,14,10,10,10,8,10,5]] ∧
    prefixPredecessors [1,9,11,0,10,18,9,15] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,10,5] = [] ∧
    prefixPredecessors [6,18,9,3,13,15,12,5] = [[3,9,4,11,16,7,6,2]] ∧
    prefixPredecessors [3,9,4,11,16,7,6,2] = [[1,9,12,5,8,3,13,0],[1,14,11,15,7,13,12,10]] ∧
    prefixPredecessors [1,9,12,5,8,3,13,0] = [] ∧
    prefixPredecessors [1,14,11,15,7,13,12,10] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,14,2] = [[6,18,4,4,3,16,6,11],[6,18,9,3,13,15,16,10]] ∧
    prefixPredecessors [6,18,4,4,3,16,6,11] = [[3,9,2,2,1,18,2,15]] ∧
    prefixPredecessors [6,18,9,3,13,15,16,10] = [[3,9,4,11,16,7,8,5]] ∧
    prefixPredecessors [3,9,4,11,16,7,8,5] = [[1,9,12,5,8,3,14,2],[1,14,11,15,7,13,13,12]] ∧
    prefixPredecessors [1,9,12,5,8,3,14,2] = [] ∧
    prefixPredecessors [1,14,11,15,7,13,13,12] = [] ∧
    prefixPredecessors [13,16,9,8,7,12,14,11] = [[6,18,4,4,3,16,6,15],[6,18,9,3,13,15,16,15]] ∧
    prefixPredecessors [6,18,4,4,3,16,6,15] = [[3,9,2,2,1,18,2,17]] ∧
    prefixPredecessors [6,18,9,3,13,15,16,15] = [[3,9,4,11,16,7,8,7]] ∧
    prefixPredecessors [13,16,9,8,16,3,5,2] = [[6,18,4,4,8,1,12,10],[6,18,9,3,18,1,2,11]] ∧
    prefixPredecessors [6,18,4,4,8,1,12,10] = [[3,9,2,2,4,0,16,4]] ∧
    prefixPredecessors [6,18,9,3,18,1,2,11] = [[3,9,4,11,18,10,0,15]] ∧
    prefixPredecessors [13,16,9,8,16,3,5,11] = [[6,18,4,4,8,1,12,15],[6,18,9,3,18,1,2,15]] ∧
    prefixPredecessors [6,18,4,4,8,1,12,15] = [[3,9,2,2,4,0,16,7]] ∧
    prefixPredecessors [3,9,2,2,4,0,16,7] = [[1,14,10,10,11,9,17,13]] ∧
    prefixPredecessors [1,14,10,10,11,9,17,13] = [] ∧
    prefixPredecessors [6,18,9,3,18,1,2,15] = [[3,9,4,11,18,10,0,17]] ∧
    prefixPredecessors [3,9,4,11,18,10,0,17] = [[1,9,12,5,9,5,0,8]] ∧
    prefixPredecessors [1,9,12,5,9,5,0,8] = [] := by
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
    prefixPredecessors [13,16,9,8,16,3,14,2] = [[6,18,4,4,8,1,17,0],[6,18,9,3,18,1,7,1]] ∧
    prefixPredecessors [6,18,4,4,8,1,17,0] = [[3,9,2,2,4,0,18,9]] ∧
    prefixPredecessors [6,18,9,3,18,1,7,1] = [[3,9,4,11,18,10,3,0]] ∧
    prefixPredecessors [13,16,9,8,16,3,14,11] = [[6,18,4,4,8,1,17,5],[6,18,9,3,18,1,7,5]] ∧
    prefixPredecessors [6,18,4,4,8,1,17,5] = [[3,9,2,2,4,0,18,12]] ∧
    prefixPredecessors [3,9,2,2,4,0,18,12] = [[1,14,10,10,11,9,18,15]] ∧
    prefixPredecessors [6,18,9,3,18,1,7,5] = [[3,9,4,11,18,10,3,2]] ∧
    prefixPredecessors [13,16,9,8,16,12,5,2] = [[6,18,4,4,8,6,2,11],[6,18,9,3,18,5,12,10]] ∧
    prefixPredecessors [6,18,4,4,8,6,2,11] = [[3,9,2,2,4,3,1,5]] ∧
    prefixPredecessors [6,18,9,3,18,5,12,10] = [[3,9,4,11,18,12,5,15]] ∧
    prefixPredecessors [3,9,4,11,18,12,5,15] = [[1,9,12,5,9,6,2,17],[1,14,11,15,8,16,2,7]] ∧
    prefixPredecessors [13,16,9,8,16,12,5,11] = [[6,18,4,4,8,6,2,15],[6,18,9,3,18,5,12,15]] ∧
    prefixPredecessors [6,18,4,4,8,6,2,15] = [[3,9,2,2,4,3,1,7]] ∧
    prefixPredecessors [3,9,2,2,4,3,1,7] = [[1,9,11,0,12,1,0,13],[1,14,10,10,11,11,0,3]] ∧
    prefixPredecessors [1,9,11,0,12,1,0,13] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,0,3] = [] ∧
    prefixPredecessors [6,18,9,3,18,5,12,15] = [[3,9,4,11,18,12,5,17]] ∧
    prefixPredecessors [3,9,4,11,18,12,5,17] = [[1,9,12,5,9,6,2,18],[1,14,11,15,8,16,2,8]] ∧
    prefixPredecessors [1,9,12,5,9,6,2,18] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,2,8] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,14,2] = [[6,18,4,4,8,6,7,1],[6,18,9,3,18,5,17,0]] ∧
    prefixPredecessors [6,18,4,4,8,6,7,1] = [[3,9,2,2,4,3,3,10]] ∧
    prefixPredecessors [6,18,9,3,18,5,17,0] = [[3,9,4,11,18,12,8,0]] ∧
    prefixPredecessors [3,9,4,11,18,12,8,0] = [[1,9,12,5,9,6,4,0],[1,14,11,15,8,16,3,10]] ∧
    prefixPredecessors [1,9,12,5,9,6,4,0] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,3,10] = [] ∧
    prefixPredecessors [13,16,9,8,16,12,14,11] = [[6,18,4,4,8,6,7,5],[6,18,9,3,18,5,17,5]] ∧
    prefixPredecessors [6,18,4,4,8,6,7,5] = [[3,9,2,2,4,3,3,12]] ∧
    prefixPredecessors [6,18,9,3,18,5,17,5] = [[3,9,4,11,18,12,8,2]] ∧
    prefixPredecessors [18,5,9,16,5,13,6,2] = [[9,2,9,18,2,6,13,0],[9,2,14,17,12,6,3,1]] ∧
    prefixPredecessors [9,2,9,18,2,6,13,0] = [[4,11,4,9,1,3,6,10],[4,11,9,8,11,2,16,9]] ∧
    prefixPredecessors [4,11,4,9,1,3,6,10] = [[2,5,12,4,0,11,12,14],[2,5,12,9,0,1,13,4]] := by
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
    prefixPredecessors [2,5,12,4,0,11,12,14] = [[1,2,16,1,10,5,6,7]] ∧
    prefixPredecessors [1,2,16,1,10,5,6,7] = [] ∧
    prefixPredecessors [2,5,12,9,0,1,13,4] = [[1,2,16,4,0,0,16,11]] ∧
    prefixPredecessors [1,2,16,4,0,0,16,11] = [] ∧
    prefixPredecessors [4,11,9,8,11,2,16,9] = [[2,5,9,14,5,1,8,4],[2,5,14,13,15,0,18,4],[2,5,14,13,15,0,18,9]] ∧
    prefixPredecessors [2,5,9,14,5,1,8,4] = [[1,2,9,17,2,0,14,1],[1,2,14,16,12,0,4,2]] ∧
    prefixPredecessors [1,2,9,17,2,0,14,1] = [] ∧
    prefixPredecessors [1,2,14,16,12,0,4,2] = [] ∧
    prefixPredecessors [2,5,14,13,15,0,18,4] = [[1,2,17,6,7,10,8,12]] ∧
    prefixPredecessors [1,2,17,6,7,10,8,12] = [] ∧
    prefixPredecessors [2,5,14,13,15,0,18,9] = [[1,2,17,6,7,10,8,9],[1,2,17,6,7,10,8,14]] ∧
    prefixPredecessors [1,2,17,6,7,10,8,9] = [] ∧
    prefixPredecessors [1,2,17,6,7,10,8,14] = [] ∧
    prefixPredecessors [9,2,14,17,12,6,3,1] = [[4,11,6,18,15,12,11,0]] ∧
    prefixPredecessors [4,11,6,18,15,12,11,0] = [] ∧
    prefixPredecessors [18,5,9,16,5,13,6,11] = [[9,2,9,18,2,6,13,5],[9,2,14,17,12,6,3,5]] ∧
    prefixPredecessors [9,2,9,18,2,6,13,5] = [[4,11,4,9,1,3,6,12],[4,11,9,8,11,2,16,12]] ∧
    prefixPredecessors [4,11,4,9,1,3,6,12] = [[2,5,12,4,0,11,12,15],[2,5,12,9,0,1,13,5]] ∧
    prefixPredecessors [2,5,12,4,0,11,12,15] = [[1,2,16,1,10,5,6,7]] ∧
    prefixPredecessors [2,5,12,9,0,1,13,5] = [[1,2,16,4,0,0,16,12]] ∧
    prefixPredecessors [1,2,16,4,0,0,16,12] = [] ∧
    prefixPredecessors [4,11,9,8,11,2,16,12] = [[2,5,9,14,5,1,8,6],[2,5,14,13,15,0,18,5]] ∧
    prefixPredecessors [2,5,9,14,5,1,8,6] = [[1,2,9,17,2,0,14,2],[1,2,14,16,12,0,4,3]] ∧
    prefixPredecessors [1,2,9,17,2,0,14,2] = [] ∧
    prefixPredecessors [1,2,14,16,12,0,4,3] = [] ∧
    prefixPredecessors [2,5,14,13,15,0,18,5] = [[1,2,17,6,7,10,8,12]] ∧
    prefixPredecessors [9,2,14,17,12,6,3,5] = [[4,11,6,18,15,12,11,2]] ∧
    prefixPredecessors [4,11,6,18,15,12,11,2] = [[2,5,13,8,17,15,15,0]] ∧
    prefixPredecessors [2,5,13,8,17,15,15,0] = [[1,2,16,13,18,7,7,10]] ∧
    prefixPredecessors [1,2,16,13,18,7,7,10] = [] ∧
    prefixPredecessors [18,5,9,16,5,13,15,2] = [[9,2,9,18,2,6,17,10],[9,2,14,17,12,6,7,11]] ∧
    prefixPredecessors [9,2,9,18,2,6,17,10] = [[4,11,4,9,1,3,8,15],[4,11,9,8,11,2,18,14]] := by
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
    prefixPredecessors [4,11,4,9,1,3,8,15] = [[2,5,12,4,0,11,13,17],[2,5,12,9,0,1,14,7]] ∧
    prefixPredecessors [2,5,12,4,0,11,13,17] = [[1,2,16,1,10,5,6,18]] ∧
    prefixPredecessors [1,2,16,1,10,5,6,18] = [] ∧
    prefixPredecessors [2,5,12,9,0,1,14,7] = [[1,2,16,4,0,0,17,3]] ∧
    prefixPredecessors [1,2,16,4,0,0,17,3] = [] ∧
    prefixPredecessors [4,11,9,8,11,2,18,14] = [[2,5,9,14,5,1,9,7]] ∧
    prefixPredecessors [2,5,9,14,5,1,9,7] = [[1,2,9,17,2,0,9,13],[1,2,9,17,2,0,14,13],[1,2,14,16,12,0,4,13]] ∧
    prefixPredecessors [1,2,9,17,2,0,9,13] = [] ∧
    prefixPredecessors [1,2,9,17,2,0,14,13] = [] ∧
    prefixPredecessors [1,2,14,16,12,0,4,13] = [] ∧
    prefixPredecessors [9,2,14,17,12,6,7,11] = [[4,11,6,18,15,12,13,5]] ∧
    prefixPredecessors [4,11,6,18,15,12,13,5] = [[2,5,13,8,17,15,16,2]] ∧
    prefixPredecessors [2,5,13,8,17,15,16,2] = [[1,2,16,13,18,7,8,1]] ∧
    prefixPredecessors [1,2,16,13,18,7,8,1] = [] ∧
    prefixPredecessors [18,5,9,16,5,13,15,11] = [[9,2,9,18,2,6,17,15],[9,2,14,17,12,6,7,15]] ∧
    prefixPredecessors [9,2,9,18,2,6,17,15] = [[4,11,4,9,1,3,8,17],[4,11,9,8,11,2,18,17]] ∧
    prefixPredecessors [4,11,4,9,1,3,8,17] = [[2,5,12,4,0,11,13,18],[2,5,12,9,0,1,14,8]] ∧
    prefixPredecessors [2,5,12,4,0,11,13,18] = [] ∧
    prefixPredecessors [2,5,12,9,0,1,14,8] = [[1,2,16,4,0,0,17,3]] ∧
    prefixPredecessors [4,11,9,8,11,2,18,17] = [[2,5,9,14,5,1,9,8]] ∧
    prefixPredecessors [2,5,9,14,5,1,9,8] = [[1,2,9,17,2,0,9,14],[1,2,9,17,2,0,14,13],[1,2,14,16,12,0,4,14]] ∧
    prefixPredecessors [1,2,9,17,2,0,9,14] = [] ∧
    prefixPredecessors [1,2,14,16,12,0,4,14] = [] ∧
    prefixPredecessors [9,2,14,17,12,6,7,15] = [[4,11,6,18,15,12,13,7]] ∧
    prefixPredecessors [4,11,6,18,15,12,13,7] = [[2,5,13,8,17,15,16,3],[13,16,9,8,7,5,17,9],[13,16,9,8,7,14,17,9],[13,16,9,8,16,5,17,9],[13,16,9,8,16,14,17,9]] ∧
    prefixPredecessors [2,5,13,8,17,15,16,3] = [[1,2,16,13,18,7,8,1]] ∧
    prefixPredecessors [13,16,9,8,7,5,17,9] = [[6,18,4,4,3,12,18,4],[6,18,4,4,3,12,18,9],[6,18,9,3,13,12,8,4]] ∧
    prefixPredecessors [6,18,4,4,3,12,18,4] = [[3,9,2,2,1,16,8,12]] ∧
    prefixPredecessors [3,9,2,2,1,16,8,12] = [[1,9,11,0,10,17,13,15],[1,14,10,10,10,7,14,5]] ∧
    prefixPredecessors [1,9,11,0,10,17,13,15] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,14,5] = [] ∧
    prefixPredecessors [6,18,4,4,3,12,18,9] = [[3,9,2,2,1,16,8,9],[3,9,2,2,1,16,8,14]] := by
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
    prefixPredecessors [3,9,2,2,1,16,8,9] = [[1,9,11,0,10,17,13,14],[1,14,10,10,10,7,14,4],[1,14,10,10,10,7,14,9]] ∧
    prefixPredecessors [1,9,11,0,10,17,13,14] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,14,4] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,14,9] = [] ∧
    prefixPredecessors [3,9,2,2,1,16,8,14] = [[1,9,11,0,10,17,13,16],[1,14,10,10,10,7,14,6]] ∧
    prefixPredecessors [1,9,11,0,10,17,13,16] = [] ∧
    prefixPredecessors [1,14,10,10,10,7,14,6] = [] ∧
    prefixPredecessors [6,18,9,3,13,12,8,4] = [[3,9,4,11,16,5,14,1]] ∧
    prefixPredecessors [3,9,4,11,16,5,14,1] = [[1,9,12,5,8,2,17,0],[1,14,11,15,7,12,16,10]] ∧
    prefixPredecessors [1,9,12,5,8,2,17,0] = [] ∧
    prefixPredecessors [1,14,11,15,7,12,16,10] = [] ∧
    prefixPredecessors [13,16,9,8,7,14,17,9] = [[6,18,4,4,3,17,8,4],[6,18,9,3,13,16,18,4],[6,18,9,3,13,16,18,9]] ∧
    prefixPredecessors [6,18,4,4,3,17,8,4] = [[3,9,2,2,1,18,13,11]] ∧
    prefixPredecessors [3,9,2,2,1,18,13,11] = [[1,9,11,0,10,18,16,5],[1,14,10,10,10,8,16,15]] ∧
    prefixPredecessors [1,9,11,0,10,18,16,5] = [] ∧
    prefixPredecessors [1,14,10,10,10,8,16,15] = [] ∧
    prefixPredecessors [6,18,9,3,13,16,18,4] = [] ∧
    prefixPredecessors [6,18,9,3,13,16,18,9] = [] ∧
    prefixPredecessors [13,16,9,8,16,5,17,9] = [[6,18,4,4,8,2,18,14],[6,18,9,3,18,2,8,9],[6,18,9,3,18,2,8,14]] ∧
    prefixPredecessors [6,18,4,4,8,2,18,14] = [[3,9,2,2,4,1,9,7]] ∧
    prefixPredecessors [3,9,2,2,4,1,9,7] = [[1,9,11,0,12,0,4,13],[1,14,10,10,11,10,4,3],[1,14,10,10,11,10,9,3]] ∧
    prefixPredecessors [1,9,11,0,12,0,4,13] = [] ∧
    prefixPredecessors [1,14,10,10,11,10,4,3] = [] ∧
    prefixPredecessors [1,14,10,10,11,10,9,3] = [] ∧
    prefixPredecessors [6,18,9,3,18,2,8,9] = [[3,9,4,11,18,10,13,14]] ∧
    prefixPredecessors [3,9,4,11,18,10,13,14] = [[1,9,12,5,9,5,6,17],[1,14,11,15,8,15,6,7]] ∧
    prefixPredecessors [1,9,12,5,9,5,6,17] = [] ∧
    prefixPredecessors [1,14,11,15,8,15,6,7] = [] ∧
    prefixPredecessors [6,18,9,3,18,2,8,14] = [[3,9,4,11,18,10,13,16]] ∧
    prefixPredecessors [3,9,4,11,18,10,13,16] = [[1,9,12,5,9,5,6,18],[1,14,11,15,8,15,6,8]] ∧
    prefixPredecessors [1,9,12,5,9,5,6,18] = [] ∧
    prefixPredecessors [1,14,11,15,8,15,6,8] = [] := by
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

#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows05.rows_15

end Actual196CommonHeadEighteenThirdSavedRows05
