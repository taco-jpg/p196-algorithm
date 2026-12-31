import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows06

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [13,16,9,8,16,14,17,9] = [[6,18,4,4,8,7,8,9],[6,18,4,4,8,7,8,14],[6,18,9,3,18,6,18,14]] ∧
    prefixPredecessors [6,18,4,4,8,7,8,9] = [[3,9,2,2,4,3,14,4],[3,9,2,2,4,3,14,9]] ∧
    prefixPredecessors [3,9,2,2,4,3,14,4] = [[1,9,11,0,12,1,7,2],[1,14,10,10,11,11,6,12]] ∧
    prefixPredecessors [1,9,11,0,12,1,7,2] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,6,12] = [] ∧
    prefixPredecessors [3,9,2,2,4,3,14,9] = [[1,9,11,0,12,1,7,4],[1,14,10,10,11,11,6,9],[1,14,10,10,11,11,6,14]] ∧
    prefixPredecessors [1,9,11,0,12,1,7,4] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,6,9] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,6,14] = [] ∧
    prefixPredecessors [6,18,4,4,8,7,8,14] = [[3,9,2,2,4,3,14,6]] ∧
    prefixPredecessors [3,9,2,2,4,3,14,6] = [[1,9,11,0,12,1,7,3],[1,14,10,10,11,11,6,13]] ∧
    prefixPredecessors [1,9,11,0,12,1,7,3] = [] ∧
    prefixPredecessors [1,14,10,10,11,11,6,13] = [] ∧
    prefixPredecessors [6,18,9,3,18,6,18,14] = [[3,9,4,11,18,12,18,16]] ∧
    prefixPredecessors [3,9,4,11,18,12,18,16] = [[1,9,12,5,9,6,9,8],[1,14,11,15,8,16,8,18]] ∧
    prefixPredecessors [1,9,12,5,9,6,9,8] = [] ∧
    prefixPredecessors [1,14,11,15,8,16,8,18] = [] ∧
    prefixPredecessors [18,5,9,16,14,4,6,2] = [[9,2,9,18,6,12,2,11],[9,2,14,17,16,11,12,10]] ∧
    prefixPredecessors [9,2,9,18,6,12,2,11] = [[4,11,4,9,3,6,1,5],[4,11,9,8,13,5,11,5]] ∧
    prefixPredecessors [4,11,4,9,3,6,1,5] = [[2,5,12,4,1,13,0,2],[2,5,12,9,1,3,0,12]] ∧
    prefixPredecessors [2,5,12,4,1,13,0,2] = [] ∧
    prefixPredecessors [2,5,12,9,1,3,0,12] = [[1,2,16,4,0,11,9,15],[1,2,16,9,0,1,10,5]] ∧
    prefixPredecessors [1,2,16,4,0,11,9,15] = [] ∧
    prefixPredecessors [1,2,16,9,0,1,10,5] = [] ∧
    prefixPredecessors [4,11,9,8,13,5,11,5] = [[2,5,9,14,6,2,15,12],[2,5,14,13,16,2,5,12]] ∧
    prefixPredecessors [2,5,9,14,6,2,15,12] = [[1,2,9,17,2,11,7,6],[1,2,14,16,12,10,17,5]] ∧
    prefixPredecessors [1,2,9,17,2,11,7,6] = [] ∧
    prefixPredecessors [1,2,14,16,12,10,17,5] = [] ∧
    prefixPredecessors [2,5,14,13,16,2,5,12] = [[1,2,17,6,8,1,2,16]] ∧
    prefixPredecessors [1,2,17,6,8,1,2,16] = [] ∧
    prefixPredecessors [9,2,14,17,16,11,12,10] = [[4,11,6,18,17,15,5,15]] ∧
    prefixPredecessors [4,11,6,18,17,15,5,15] = [[2,5,13,8,18,17,2,7],[13,16,9,8,18,15,9,5]] := by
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
    prefixPredecessors [2,5,13,8,18,17,2,7] = [[1,2,16,13,18,18,0,13]] ∧
    prefixPredecessors [1,2,16,13,18,18,0,13] = [] ∧
    prefixPredecessors [13,16,9,8,18,15,9,5] = [[6,18,4,4,9,7,9,12],[6,18,4,4,9,7,14,12]] ∧
    prefixPredecessors [6,18,4,4,9,7,9,12] = [[3,9,2,2,4,13,14,5]] ∧
    prefixPredecessors [3,9,2,2,4,13,14,5] = [[1,9,11,0,12,6,7,2],[1,14,10,10,11,16,6,12]] ∧
    prefixPredecessors [1,9,11,0,12,6,7,2] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,6,12] = [] ∧
    prefixPredecessors [6,18,4,4,9,7,14,12] = [[3,9,2,2,4,13,16,15]] ∧
    prefixPredecessors [3,9,2,2,4,13,16,15] = [[1,9,11,0,12,6,8,7],[1,14,10,10,11,16,7,17]] ∧
    prefixPredecessors [1,9,11,0,12,6,8,7] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,7,17] = [] ∧
    prefixPredecessors [18,5,9,16,14,4,6,11] = [[9,2,9,18,6,12,2,15],[9,2,14,17,16,11,12,15]] ∧
    prefixPredecessors [9,2,9,18,6,12,2,15] = [[4,11,4,9,3,6,1,7],[4,11,9,8,13,5,11,7]] ∧
    prefixPredecessors [4,11,4,9,3,6,1,7] = [[2,5,12,4,1,13,0,3],[2,5,12,9,1,3,0,13]] ∧
    prefixPredecessors [2,5,12,4,1,13,0,3] = [] ∧
    prefixPredecessors [2,5,12,9,1,3,0,13] = [[1,2,16,4,0,11,9,16],[1,2,16,9,0,1,10,6]] ∧
    prefixPredecessors [1,2,16,4,0,11,9,16] = [] ∧
    prefixPredecessors [1,2,16,9,0,1,10,6] = [] ∧
    prefixPredecessors [4,11,9,8,13,5,11,7] = [[2,5,9,14,6,2,15,13],[2,5,14,13,16,2,5,13]] ∧
    prefixPredecessors [2,5,9,14,6,2,15,13] = [[1,2,9,17,2,11,7,6],[1,2,14,16,12,10,17,6]] ∧
    prefixPredecessors [1,2,14,16,12,10,17,6] = [] ∧
    prefixPredecessors [2,5,14,13,16,2,5,13] = [[1,2,17,6,8,1,2,16]] ∧
    prefixPredecessors [9,2,14,17,16,11,12,15] = [[4,11,6,18,17,15,5,17]] ∧
    prefixPredecessors [4,11,6,18,17,15,5,17] = [[2,5,13,8,18,17,2,8],[13,16,9,8,18,15,9,7]] ∧
    prefixPredecessors [2,5,13,8,18,17,2,8] = [[1,2,16,13,18,18,0,14]] ∧
    prefixPredecessors [1,2,16,13,18,18,0,14] = [] ∧
    prefixPredecessors [13,16,9,8,18,15,9,7] = [[6,18,4,4,9,7,9,13],[6,18,4,4,9,7,14,13]] ∧
    prefixPredecessors [6,18,4,4,9,7,9,13] = [[3,9,2,2,4,13,14,6]] ∧
    prefixPredecessors [3,9,2,2,4,13,14,6] = [[1,9,11,0,12,6,7,3],[1,14,10,10,11,16,6,13]] ∧
    prefixPredecessors [1,9,11,0,12,6,7,3] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,6,13] = [] ∧
    prefixPredecessors [6,18,4,4,9,7,14,13] = [[3,9,2,2,4,13,16,16]] := by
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
    prefixPredecessors [3,9,2,2,4,13,16,16] = [[1,9,11,0,12,6,8,8],[1,14,10,10,11,16,7,18]] ∧
    prefixPredecessors [1,9,11,0,12,6,8,8] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,7,18] = [] ∧
    prefixPredecessors [18,5,9,16,14,4,15,2] = [[9,2,9,18,6,12,7,1],[9,2,14,17,16,11,17,0]] ∧
    prefixPredecessors [9,2,9,18,6,12,7,1] = [[4,11,4,9,3,6,3,10],[4,11,9,8,13,5,13,10]] ∧
    prefixPredecessors [4,11,4,9,3,6,3,10] = [[2,5,12,4,1,13,1,5],[2,5,12,9,1,3,1,15]] ∧
    prefixPredecessors [2,5,12,4,1,13,1,5] = [[1,2,16,1,10,16,0,2]] ∧
    prefixPredecessors [1,2,16,1,10,16,0,2] = [] ∧
    prefixPredecessors [2,5,12,9,1,3,1,15] = [[1,2,16,4,0,11,10,7],[1,2,16,9,0,1,10,17],[11,3,9,0,1,11,9,5],[11,3,9,0,10,11,9,5],[11,3,18,0,1,11,9,5],[11,3,18,0,10,11,9,5],[11,3,18,9,10,11,9,5],[11,12,18,0,1,11,9,5],[11,12,18,0,10,11,9,5],[11,12,18,9,10,11,9,5]] ∧
    prefixPredecessors [1,2,16,4,0,11,10,7] = [] ∧
    prefixPredecessors [1,2,16,9,0,1,10,17] = [] ∧
    prefixPredecessors [11,3,9,0,1,11,9,5] = [] ∧
    prefixPredecessors [11,3,9,0,10,11,9,5] = [] ∧
    prefixPredecessors [11,3,18,0,1,11,9,5] = [[5,11,18,9,10,5,4,12]] ∧
    prefixPredecessors [5,11,18,9,10,5,4,12] = [[2,15,18,14,4,12,11,15]] ∧
    prefixPredecessors [2,15,18,14,4,12,11,15] = [] ∧
    prefixPredecessors [11,3,18,0,10,11,9,5] = [[5,11,18,9,14,15,4,2],[5,11,18,9,14,15,9,2]] ∧
    prefixPredecessors [5,11,18,9,14,15,4,2] = [[2,15,18,14,6,17,11,10]] ∧
    prefixPredecessors [2,15,18,14,6,17,11,10] = [] ∧
    prefixPredecessors [5,11,18,9,14,15,9,2] = [[2,15,18,14,6,17,14,0]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,0] = [] ∧
    prefixPredecessors [11,3,18,9,10,11,9,5] = [[5,11,18,14,4,15,14,2]] ∧
    prefixPredecessors [5,11,18,14,4,15,14,2] = [[2,15,18,16,11,17,6,11]] ∧
    prefixPredecessors [2,15,18,16,11,17,6,11] = [] ∧
    prefixPredecessors [11,12,18,0,1,11,9,5] = [[5,16,8,10,0,5,9,12],[5,16,8,10,0,5,14,12]] ∧
    prefixPredecessors [5,16,8,10,0,5,9,12] = [] ∧
    prefixPredecessors [5,16,8,10,0,5,14,12] = [] ∧
    prefixPredecessors [11,12,18,0,10,11,9,5] = [[5,16,8,10,4,15,14,2]] ∧
    prefixPredecessors [5,16,8,10,4,15,14,2] = [[2,18,3,15,1,17,16,10]] ∧
    prefixPredecessors [2,18,3,15,1,17,16,10] = [[1,9,1,17,10,8,8,5]] ∧
    prefixPredecessors [1,9,1,17,10,8,8,5] = [] ∧
    prefixPredecessors [11,12,18,9,10,11,9,5] = [[5,16,8,9,15,5,4,12],[5,16,8,14,14,15,4,2],[5,16,8,14,14,15,9,2]] := by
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
    prefixPredecessors [5,16,8,9,15,5,4,12] = [[2,18,3,9,17,12,1,16],[2,18,3,14,17,2,2,6]] ∧
    prefixPredecessors [2,18,3,9,17,12,1,16] = [[1,9,1,9,18,15,10,7],[1,9,1,14,18,5,10,17]] ∧
    prefixPredecessors [1,9,1,9,18,15,10,7] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,10,17] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,2,6] = [[1,9,1,17,8,1,1,3]] ∧
    prefixPredecessors [1,9,1,17,8,1,1,3] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,4,2] = [[2,18,3,17,6,17,11,10]] ∧
    prefixPredecessors [2,18,3,17,6,17,11,10] = [[1,9,1,18,12,18,5,5]] ∧
    prefixPredecessors [1,9,1,18,12,18,5,5] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,9,2] = [[2,18,3,17,6,17,14,0]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,0] = [[1,9,1,18,12,18,6,10]] ∧
    prefixPredecessors [1,9,1,18,12,18,6,10] = [] ∧
    prefixPredecessors [4,11,9,8,13,5,13,10] = [[2,5,9,14,6,2,16,14],[2,5,14,13,16,2,6,15]] ∧
    prefixPredecessors [2,5,9,14,6,2,16,14] = [[1,2,9,17,2,11,7,17],[1,2,14,16,12,10,17,16]] ∧
    prefixPredecessors [1,2,9,17,2,11,7,17] = [] ∧
    prefixPredecessors [1,2,14,16,12,10,17,16] = [] ∧
    prefixPredecessors [2,5,14,13,16,2,6,15] = [[1,2,17,6,8,1,3,7]] ∧
    prefixPredecessors [1,2,17,6,8,1,3,7] = [] ∧
    prefixPredecessors [9,2,14,17,16,11,17,0] = [[4,11,6,18,17,15,8,0]] ∧
    prefixPredecessors [4,11,6,18,17,15,8,0] = [[2,5,13,8,18,17,3,10]] ∧
    prefixPredecessors [2,5,13,8,18,17,3,10] = [[1,2,16,13,18,18,1,5]] ∧
    prefixPredecessors [1,2,16,13,18,18,1,5] = [] ∧
    prefixPredecessors [18,5,9,16,14,4,15,11] = [[9,2,9,18,6,12,7,5],[9,2,14,17,16,11,17,5]] ∧
    prefixPredecessors [9,2,9,18,6,12,7,5] = [[4,11,4,9,3,6,3,12],[4,11,9,8,13,5,13,12]] ∧
    prefixPredecessors [4,11,4,9,3,6,3,12] = [[2,5,12,4,1,13,1,6],[2,5,12,9,1,3,1,16]] ∧
    prefixPredecessors [2,5,12,4,1,13,1,6] = [[1,2,16,1,10,16,0,3]] ∧
    prefixPredecessors [1,2,16,1,10,16,0,3] = [] ∧
    prefixPredecessors [2,5,12,9,1,3,1,16] = [[1,2,16,4,0,11,10,7],[1,2,16,9,0,1,10,17],[11,3,9,0,1,11,9,6],[11,3,9,0,10,11,9,6],[11,3,18,0,1,11,9,6],[11,3,18,0,10,11,9,6],[11,3,18,9,10,11,9,6],[11,12,18,0,1,11,9,6],[11,12,18,0,10,11,9,6],[11,12,18,9,10,11,9,6]] ∧
    prefixPredecessors [11,3,9,0,1,11,9,6] = [] ∧
    prefixPredecessors [11,3,9,0,10,11,9,6] = [] ∧
    prefixPredecessors [11,3,18,0,1,11,9,6] = [[5,11,18,9,10,5,4,13]] ∧
    prefixPredecessors [5,11,18,9,10,5,4,13] = [[2,15,18,14,4,12,11,16]] := by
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
    prefixPredecessors [2,15,18,14,4,12,11,16] = [] ∧
    prefixPredecessors [11,3,18,0,10,11,9,6] = [[5,11,18,9,14,15,4,3],[5,11,18,9,14,15,9,2]] ∧
    prefixPredecessors [5,11,18,9,14,15,4,3] = [[2,15,18,14,6,17,11,11]] ∧
    prefixPredecessors [2,15,18,14,6,17,11,11] = [] ∧
    prefixPredecessors [11,3,18,9,10,11,9,6] = [[5,11,18,14,4,15,14,2]] ∧
    prefixPredecessors [11,12,18,0,1,11,9,6] = [[5,16,8,10,0,5,9,13],[5,16,8,10,0,5,14,12]] ∧
    prefixPredecessors [5,16,8,10,0,5,9,13] = [] ∧
    prefixPredecessors [11,12,18,0,10,11,9,6] = [[5,16,8,10,4,15,14,2]] ∧
    prefixPredecessors [11,12,18,9,10,11,9,6] = [[5,16,8,9,15,5,4,13],[5,16,8,14,14,15,4,3],[5,16,8,14,14,15,9,2]] ∧
    prefixPredecessors [5,16,8,9,15,5,4,13] = [[2,18,3,9,17,12,1,16],[2,18,3,14,17,2,2,6]] ∧
    prefixPredecessors [5,16,8,14,14,15,4,3] = [[2,18,3,17,6,17,11,11]] ∧
    prefixPredecessors [2,18,3,17,6,17,11,11] = [[1,9,1,18,12,18,5,5]] ∧
    prefixPredecessors [4,11,9,8,13,5,13,12] = [[2,5,9,14,6,2,16,15],[2,5,14,13,16,2,6,16]] ∧
    prefixPredecessors [2,5,9,14,6,2,16,15] = [[1,2,9,17,2,11,7,17],[1,2,14,16,12,10,17,17]] ∧
    prefixPredecessors [1,2,14,16,12,10,17,17] = [] ∧
    prefixPredecessors [2,5,14,13,16,2,6,16] = [[1,2,17,6,8,1,3,8]] ∧
    prefixPredecessors [1,2,17,6,8,1,3,8] = [] ∧
    prefixPredecessors [9,2,14,17,16,11,17,5] = [[4,11,6,18,17,15,8,2]] ∧
    prefixPredecessors [4,11,6,18,17,15,8,2] = [[2,5,13,8,18,17,3,11],[13,16,9,8,9,6,2,0],[13,16,9,8,9,6,11,0],[13,16,9,8,9,6,11,9],[13,16,9,8,18,6,2,0],[13,16,9,8,18,6,11,0],[13,16,9,8,18,6,11,9],[13,16,9,8,18,15,2,0],[13,16,9,8,18,15,11,0],[13,16,9,8,18,15,11,9]] ∧
    prefixPredecessors [2,5,13,8,18,17,3,11] = [[1,2,16,13,18,18,1,5]] ∧
    prefixPredecessors [13,16,9,8,9,6,2,0] = [[6,18,4,4,4,13,0,10],[6,18,9,3,9,13,0,10],[6,18,9,3,14,12,10,9]] ∧
    prefixPredecessors [6,18,4,4,4,13,0,10] = [[3,9,2,2,2,6,10,4]] ∧
    prefixPredecessors [3,9,2,2,2,6,10,4] = [[1,9,11,0,11,2,15,1],[1,14,10,10,10,12,14,11]] ∧
    prefixPredecessors [1,9,11,0,11,2,15,1] = [] ∧
    prefixPredecessors [1,14,10,10,10,12,14,11] = [] ∧
    prefixPredecessors [6,18,9,3,9,13,0,10] = [[3,9,4,11,14,6,0,5]] ∧
    prefixPredecessors [3,9,4,11,14,6,0,5] = [[1,9,12,5,7,3,0,2]] ∧
    prefixPredecessors [1,9,12,5,7,3,0,2] = [] ∧
    prefixPredecessors [6,18,9,3,14,12,10,9] = [[3,9,4,11,16,15,14,14]] ∧
    prefixPredecessors [3,9,4,11,16,15,14,14] = [[1,9,12,5,8,7,17,6],[1,14,11,15,7,17,16,16]] ∧
    prefixPredecessors [1,9,12,5,8,7,17,6] = [] ∧
    prefixPredecessors [1,14,11,15,7,17,16,16] = [] := by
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
    prefixPredecessors [13,16,9,8,9,6,11,0] = [[6,18,4,4,4,13,5,0],[6,18,9,3,9,13,5,0]] ∧
    prefixPredecessors [6,18,4,4,4,13,5,0] = [[3,9,2,2,2,6,12,9]] ∧
    prefixPredecessors [3,9,2,2,2,6,12,9] = [[1,9,11,0,11,2,16,4],[1,9,11,0,11,2,16,9],[1,14,10,10,10,12,15,14]] ∧
    prefixPredecessors [1,9,11,0,11,2,16,4] = [] ∧
    prefixPredecessors [1,9,11,0,11,2,16,9] = [] ∧
    prefixPredecessors [1,14,10,10,10,12,15,14] = [] ∧
    prefixPredecessors [6,18,9,3,9,13,5,0] = [[3,9,4,11,14,6,2,10]] ∧
    prefixPredecessors [3,9,4,11,14,6,2,10] = [[1,9,12,5,7,3,1,5],[1,14,11,15,6,13,0,15]] ∧
    prefixPredecessors [1,9,12,5,7,3,1,5] = [] ∧
    prefixPredecessors [1,14,11,15,6,13,0,15] = [] ∧
    prefixPredecessors [13,16,9,8,9,6,11,9] = [[6,18,4,4,4,13,5,4],[6,18,9,3,9,13,5,4],[6,18,9,3,14,12,15,4],[6,18,9,3,14,12,15,9]] ∧
    prefixPredecessors [6,18,4,4,4,13,5,4] = [[3,9,2,2,2,6,12,11]] ∧
    prefixPredecessors [3,9,2,2,2,6,12,11] = [[1,9,11,0,11,2,16,5],[1,14,10,10,10,12,15,15]] ∧
    prefixPredecessors [1,9,11,0,11,2,16,5] = [] ∧
    prefixPredecessors [1,14,10,10,10,12,15,15] = [] ∧
    prefixPredecessors [6,18,9,3,9,13,5,4] = [[3,9,4,11,14,6,2,12]] ∧
    prefixPredecessors [3,9,4,11,14,6,2,12] = [[1,9,12,5,7,3,1,6],[1,14,11,15,6,13,0,16]] ∧
    prefixPredecessors [1,9,12,5,7,3,1,6] = [] ∧
    prefixPredecessors [1,14,11,15,6,13,0,16] = [] ∧
    prefixPredecessors [6,18,9,3,14,12,15,4] = [[3,9,4,11,16,15,17,1]] ∧
    prefixPredecessors [3,9,4,11,16,15,17,1] = [[1,9,12,5,8,7,18,10],[1,14,11,15,7,17,18,0]] ∧
    prefixPredecessors [1,9,12,5,8,7,18,10] = [] ∧
    prefixPredecessors [1,14,11,15,7,17,18,0] = [] ∧
    prefixPredecessors [6,18,9,3,14,12,15,9] = [[3,9,4,11,16,15,17,4],[3,9,4,11,16,15,17,9]] ∧
    prefixPredecessors [3,9,4,11,16,15,17,4] = [[1,9,12,5,8,7,18,11],[1,14,11,15,7,17,18,1]] ∧
    prefixPredecessors [1,9,12,5,8,7,18,11] = [] ∧
    prefixPredecessors [1,14,11,15,7,17,18,1] = [] ∧
    prefixPredecessors [3,9,4,11,16,15,17,9] = [[1,9,12,5,8,7,18,14],[1,14,11,15,7,17,18,4],[1,14,11,15,7,17,18,9]] ∧
    prefixPredecessors [1,9,12,5,8,7,18,14] = [] ∧
    prefixPredecessors [1,14,11,15,7,17,18,4] = [] ∧
    prefixPredecessors [1,14,11,15,7,17,18,9] = [] ∧
    prefixPredecessors [13,16,9,8,18,6,2,0] = [[6,18,4,4,9,3,1,0]] := by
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
    prefixPredecessors [6,18,4,4,9,3,1,0] = [] ∧
    prefixPredecessors [13,16,9,8,18,6,11,0] = [[6,18,4,4,9,3,5,10]] ∧
    prefixPredecessors [6,18,4,4,9,3,5,10] = [[3,9,2,2,4,11,12,4]] ∧
    prefixPredecessors [3,9,2,2,4,11,12,4] = [[1,9,11,0,12,5,6,2],[1,14,10,10,11,15,5,12]] ∧
    prefixPredecessors [1,9,11,0,12,5,6,2] = [] ∧
    prefixPredecessors [1,14,10,10,11,15,5,12] = [] ∧
    prefixPredecessors [13,16,9,8,18,6,11,9] = [[6,18,4,4,9,3,5,9],[6,18,4,4,9,3,5,14]] ∧
    prefixPredecessors [6,18,4,4,9,3,5,9] = [[3,9,2,2,4,11,12,4],[3,9,2,2,4,11,12,9]] ∧
    prefixPredecessors [3,9,2,2,4,11,12,9] = [[1,9,11,0,12,5,6,4],[1,14,10,10,11,15,5,9],[1,14,10,10,11,15,5,14]] ∧
    prefixPredecessors [1,9,11,0,12,5,6,4] = [] ∧
    prefixPredecessors [1,14,10,10,11,15,5,9] = [] ∧
    prefixPredecessors [1,14,10,10,11,15,5,14] = [] ∧
    prefixPredecessors [6,18,4,4,9,3,5,14] = [[3,9,2,2,4,11,12,6]] ∧
    prefixPredecessors [3,9,2,2,4,11,12,6] = [[1,9,11,0,12,5,6,3],[1,14,10,10,11,15,5,13]] ∧
    prefixPredecessors [1,9,11,0,12,5,6,3] = [] ∧
    prefixPredecessors [1,14,10,10,11,15,5,13] = [] ∧
    prefixPredecessors [13,16,9,8,18,15,2,0] = [] ∧
    prefixPredecessors [13,16,9,8,18,15,11,0] = [[6,18,4,4,9,7,15,9]] ∧
    prefixPredecessors [6,18,4,4,9,7,15,9] = [[3,9,2,2,4,13,17,4],[3,9,2,2,4,13,17,9]] ∧
    prefixPredecessors [3,9,2,2,4,13,17,4] = [[1,9,11,0,12,6,8,12],[1,14,10,10,11,16,8,2]] ∧
    prefixPredecessors [1,9,11,0,12,6,8,12] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,8,2] = [] ∧
    prefixPredecessors [3,9,2,2,4,13,17,9] = [[1,9,11,0,12,6,8,9],[1,9,11,0,12,6,8,14],[1,14,10,10,11,16,8,4]] ∧
    prefixPredecessors [1,9,11,0,12,6,8,9] = [] ∧
    prefixPredecessors [1,9,11,0,12,6,8,14] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,8,4] = [] ∧
    prefixPredecessors [13,16,9,8,18,15,11,9] = [[6,18,4,4,9,7,15,14]] ∧
    prefixPredecessors [6,18,4,4,9,7,15,14] = [[3,9,2,2,4,13,17,6]] ∧
    prefixPredecessors [3,9,2,2,4,13,17,6] = [[1,9,11,0,12,6,8,13],[1,14,10,10,11,16,8,3]] ∧
    prefixPredecessors [1,9,11,0,12,6,8,13] = [] ∧
    prefixPredecessors [1,14,10,10,11,16,8,3] = [] ∧
    prefixPredecessors [18,5,9,16,14,13,6,2] = [[9,2,9,18,6,16,12,10],[9,2,14,17,16,16,2,11]] := by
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
    prefixPredecessors [9,2,9,18,6,16,12,10] = [[4,11,4,9,3,8,6,5],[4,11,9,8,13,7,16,4]] ∧
    prefixPredecessors [4,11,4,9,3,8,6,5] = [[2,5,12,4,1,14,2,12],[2,5,12,9,1,4,3,2]] ∧
    prefixPredecessors [2,5,12,4,1,14,2,12] = [[1,2,16,1,10,16,10,15]] ∧
    prefixPredecessors [1,2,16,1,10,16,10,15] = [] ∧
    prefixPredecessors [2,5,12,9,1,4,3,2] = [[1,2,16,4,0,12,1,1],[1,2,16,9,0,2,1,11],[11,3,9,0,1,3,0,2],[11,3,9,0,1,3,0,11],[11,3,9,0,1,12,0,2],[11,3,9,0,1,12,0,11],[11,3,9,0,1,12,9,11],[11,3,9,0,10,3,0,2],[11,3,9,0,10,3,0,11],[11,3,9,0,10,12,0,2],[11,3,9,0,10,12,0,11],[11,3,9,0,10,12,9,11],[11,3,18,0,1,3,0,2],[11,3,18,0,1,3,0,11],[11,3,18,0,1,12,0,2],[11,3,18,0,1,12,0,11],[11,3,18,0,1,12,9,11],[11,3,18,0,10,3,0,2],[11,3,18,0,10,3,0,11],[11,3,18,0,10,12,0,2],[11,3,18,0,10,12,0,11],[11,3,18,0,10,12,9,11],[11,3,18,9,10,3,0,2],[11,3,18,9,10,3,0,11],[11,3,18,9,10,12,0,2],[11,3,18,9,10,12,0,11],[11,3,18,9,10,12,9,11],[11,12,18,0,1,3,0,2],[11,12,18,0,1,3,0,11],[11,12,18,0,1,12,0,2],[11,12,18,0,1,12,0,11],[11,12,18,0,1,12,9,11],[11,12,18,0,10,3,0,2],[11,12,18,0,10,3,0,11],[11,12,18,0,10,12,0,2],[11,12,18,0,10,12,0,11],[11,12,18,0,10,12,9,11],[11,12,18,9,10,3,0,2],[11,12,18,9,10,3,0,11],[11,12,18,9,10,12,0,2],[11,12,18,9,10,12,0,11],[11,12,18,9,10,12,9,11]] ∧
    prefixPredecessors [1,2,16,4,0,12,1,1] = [] ∧
    prefixPredecessors [1,2,16,9,0,2,1,11] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,0,2] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,0,11] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,0,2] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,0,11] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,9,11] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,0,2] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,0,11] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,0,2] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,0,11] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,9,11] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,0,2] = [[5,11,18,9,10,1,0,1]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,1] = [[2,15,18,14,4,10,9,10]] ∧
    prefixPredecessors [2,15,18,14,4,10,9,10] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,0,11] = [[5,11,18,9,10,1,0,5]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,5] = [[2,15,18,14,4,10,9,12]] ∧
    prefixPredecessors [2,15,18,14,4,10,9,12] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,0,2] = [[5,11,18,9,10,5,10,0]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,0] = [[2,15,18,14,4,12,14,9]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,9] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,0,11] = [[5,11,18,9,10,5,10,5]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,5] = [[2,15,18,14,4,12,14,12]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,12] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,9,11] = [[5,11,18,9,10,5,9,15],[5,11,18,9,10,5,14,15]] ∧
    prefixPredecessors [5,11,18,9,10,5,9,15] = [[2,15,18,14,4,12,14,7]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,7] = [] := by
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
    prefixPredecessors [5,11,18,9,10,5,14,15] = [[2,15,18,14,4,12,16,17]] ∧
    prefixPredecessors [2,15,18,14,4,12,16,17] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,0,2] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,0,11] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,0,2] = [[5,11,18,9,14,15,9,10]] ∧
    prefixPredecessors [5,11,18,9,14,15,9,10] = [[2,15,18,14,6,17,14,4]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,4] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,0,11] = [[5,11,18,9,14,15,9,15]] ∧
    prefixPredecessors [5,11,18,9,14,15,9,15] = [[2,15,18,14,6,17,14,7]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,7] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,9,11] = [[5,11,18,9,14,15,14,5]] ∧
    prefixPredecessors [5,11,18,9,14,15,14,5] = [[2,15,18,14,6,17,16,12]] ∧
    prefixPredecessors [2,15,18,14,6,17,16,12] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,0,2] = [[5,11,18,14,4,11,9,10]] ∧
    prefixPredecessors [5,11,18,14,4,11,9,10] = [[2,15,18,16,11,15,4,5],[2,15,18,16,11,15,9,4]] ∧
    prefixPredecessors [2,15,18,16,11,15,4,5] = [] ∧
    prefixPredecessors [2,15,18,16,11,15,9,4] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,0,11] = [[5,11,18,14,4,11,9,15]] ∧
    prefixPredecessors [5,11,18,14,4,11,9,15] = [[2,15,18,16,11,15,4,7],[2,15,18,16,11,15,9,7]] ∧
    prefixPredecessors [2,15,18,16,11,15,4,7] = [] ∧
    prefixPredecessors [2,15,18,16,11,15,9,7] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,0,2] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,0,11] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,9,11] = [[5,11,18,14,4,16,4,5],[5,11,18,14,4,16,9,5]] ∧
    prefixPredecessors [5,11,18,14,4,16,4,5] = [[2,15,18,16,11,17,11,12]] ∧
    prefixPredecessors [2,15,18,16,11,17,11,12] = [] ∧
    prefixPredecessors [5,11,18,14,4,16,9,5] = [[2,15,18,16,11,17,14,2]] ∧
    prefixPredecessors [2,15,18,16,11,17,14,2] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,0,2] = [[5,16,8,10,0,1,10,0]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,0] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,0,11] = [[5,16,8,10,0,1,10,5]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,5] = [] := by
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
    prefixPredecessors [11,12,18,0,1,12,0,2] = [[5,16,8,10,0,6,0,1]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,1] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,0,11] = [[5,16,8,10,0,6,0,5]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,5] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,9,11] = [[5,16,8,10,0,6,4,15]] ∧
    prefixPredecessors [5,16,8,10,0,6,4,15] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,0,2] = [[5,16,8,10,4,11,9,10]] ∧
    prefixPredecessors [5,16,8,10,4,11,9,10] = [[2,18,3,15,1,15,14,4]] ∧
    prefixPredecessors [2,18,3,15,1,15,14,4] = [[1,9,1,17,10,7,7,2]] ∧
    prefixPredecessors [1,9,1,17,10,7,7,2] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,0,11] = [[5,16,8,10,4,11,9,15]] ∧
    prefixPredecessors [5,16,8,10,4,11,9,15] = [[2,18,3,15,1,15,14,7]] ∧
    prefixPredecessors [2,18,3,15,1,15,14,7] = [[1,9,1,17,10,7,7,3]] ∧
    prefixPredecessors [1,9,1,17,10,7,7,3] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,0,2] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,0,11] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,9,11] = [[5,16,8,10,4,16,4,5],[5,16,8,10,4,16,9,5]] ∧
    prefixPredecessors [5,16,8,10,4,16,4,5] = [[2,18,3,15,1,18,1,12]] ∧
    prefixPredecessors [2,18,3,15,1,18,1,12] = [[1,9,1,17,10,8,10,15]] ∧
    prefixPredecessors [1,9,1,17,10,8,10,15] = [] ∧
    prefixPredecessors [5,16,8,10,4,16,9,5] = [[2,18,3,15,1,18,4,2],[2,18,3,15,1,18,9,2]] ∧
    prefixPredecessors [2,18,3,15,1,18,4,2] = [[1,9,1,17,10,8,12,0]] ∧
    prefixPredecessors [1,9,1,17,10,8,12,0] = [] ∧
    prefixPredecessors [2,18,3,15,1,18,9,2] = [[1,9,1,17,10,8,9,11],[1,9,1,17,10,8,14,10]] ∧
    prefixPredecessors [1,9,1,17,10,8,9,11] = [] ∧
    prefixPredecessors [1,9,1,17,10,8,14,10] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,0,2] = [[5,16,8,9,15,1,0,1]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,1] = [[2,18,3,14,17,0,0,0]] ∧
    prefixPredecessors [2,18,3,14,17,0,0,0] = [[1,9,1,17,8,0,0,0]] ∧
    prefixPredecessors [1,9,1,17,8,0,0,0] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,0,11] = [[5,16,8,9,15,1,0,5]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,5] = [[2,18,3,14,17,0,0,2]] := by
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
    prefixPredecessors [2,18,3,14,17,0,0,2] = [[1,9,1,17,8,0,0,1]] ∧
    prefixPredecessors [1,9,1,17,8,0,0,1] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,0,2] = [[5,16,8,9,15,5,10,0],[5,16,8,14,14,15,9,10]] ∧
    prefixPredecessors [5,16,8,9,15,5,10,0] = [[2,18,3,9,17,12,4,10],[2,18,3,14,17,2,5,0]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,10] = [[1,9,1,9,18,15,11,14],[1,9,1,14,18,5,12,4]] ∧
    prefixPredecessors [1,9,1,9,18,15,11,14] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,12,4] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,5,0] = [[1,9,1,17,8,1,2,10]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,10] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,9,10] = [[2,18,3,17,6,17,14,4]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,4] = [[1,9,1,18,12,18,6,12]] ∧
    prefixPredecessors [1,9,1,18,12,18,6,12] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,0,11] = [[5,16,8,9,15,5,10,5],[5,16,8,14,14,15,9,15]] ∧
    prefixPredecessors [5,16,8,9,15,5,10,5] = [[2,18,3,9,17,12,4,12],[2,18,3,14,17,2,5,2]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,12] = [[1,9,1,9,18,15,11,15],[1,9,1,14,18,5,12,5]] ∧
    prefixPredecessors [1,9,1,9,18,15,11,15] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,12,5] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,5,2] = [[1,9,1,17,8,1,2,11]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,11] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,9,15] = [[2,18,3,17,6,17,14,7]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,7] = [[1,9,1,18,12,18,6,13]] ∧
    prefixPredecessors [1,9,1,18,12,18,6,13] = [] ∧
    prefixPredecessors [11,12,18,9,10,12,9,11] = [[5,16,8,9,15,5,9,15],[5,16,8,9,15,5,14,15],[5,16,8,14,14,15,14,5]] ∧
    prefixPredecessors [5,16,8,9,15,5,9,15] = [[2,18,3,9,17,12,4,7],[2,18,3,9,17,12,9,7],[2,18,3,14,17,2,4,17]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,7] = [[1,9,1,9,18,15,11,13],[1,9,1,14,18,5,12,3]] ∧
    prefixPredecessors [1,9,1,9,18,15,11,13] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,12,3] = [] ∧
    prefixPredecessors [2,18,3,9,17,12,9,7] = [[1,9,1,9,18,15,14,3],[1,9,1,14,18,5,9,13],[1,9,1,14,18,5,14,13]] ∧
    prefixPredecessors [1,9,1,9,18,15,14,3] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,9,13] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,14,13] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,4,17] = [[1,9,1,17,8,1,2,8]] := by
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
    prefixPredecessors [1,9,1,17,8,1,2,8] = [] ∧
    prefixPredecessors [5,16,8,9,15,5,14,15] = [[2,18,3,9,17,12,6,17],[2,18,3,14,17,2,7,7]] ∧
    prefixPredecessors [2,18,3,9,17,12,6,17] = [[1,9,1,9,18,15,12,18],[1,9,1,14,18,5,13,8]] ∧
    prefixPredecessors [1,9,1,9,18,15,12,18] = [] ∧
    prefixPredecessors [1,9,1,14,18,5,13,8] = [] ∧
    prefixPredecessors [2,18,3,14,17,2,7,7] = [[1,9,1,17,8,1,3,13]] ∧
    prefixPredecessors [1,9,1,17,8,1,3,13] = [] ∧
    prefixPredecessors [5,16,8,14,14,15,14,5] = [[2,18,3,17,6,17,16,12]] ∧
    prefixPredecessors [2,18,3,17,6,17,16,12] = [[1,9,1,18,12,18,7,16]] ∧
    prefixPredecessors [1,9,1,18,12,18,7,16] = [] ∧
    prefixPredecessors [4,11,9,8,13,7,16,4] = [[2,5,9,14,6,3,18,1],[2,5,14,13,16,3,8,2]] ∧
    prefixPredecessors [2,5,9,14,6,3,18,1] = [[1,2,9,17,2,11,18,10],[1,2,14,16,12,11,8,10]] ∧
    prefixPredecessors [1,2,9,17,2,11,18,10] = [] ∧
    prefixPredecessors [1,2,14,16,12,11,8,10] = [] ∧
    prefixPredecessors [2,5,14,13,16,3,8,2] = [[1,2,17,6,8,1,14,0]] ∧
    prefixPredecessors [1,2,17,6,8,1,14,0] = [] ∧
    prefixPredecessors [9,2,14,17,16,16,2,11] = [[4,11,6,18,17,17,10,15]] ∧
    prefixPredecessors [4,11,6,18,17,17,10,15] = [[2,5,13,8,18,18,4,17]] ∧
    prefixPredecessors [2,5,13,8,18,18,4,17] = [[1,2,16,13,18,18,11,18]] ∧
    prefixPredecessors [1,2,16,13,18,18,11,18] = [] ∧
    prefixPredecessors [18,5,9,16,14,13,6,11] = [[9,2,9,18,6,16,12,15],[9,2,14,17,16,16,2,15]] ∧
    prefixPredecessors [9,2,9,18,6,16,12,15] = [[4,11,4,9,3,8,6,7],[4,11,9,8,13,7,16,7]] ∧
    prefixPredecessors [4,11,4,9,3,8,6,7] = [[2,5,12,4,1,14,2,13],[2,5,12,9,1,4,3,3]] ∧
    prefixPredecessors [2,5,12,4,1,14,2,13] = [[1,2,16,1,10,16,10,16]] ∧
    prefixPredecessors [1,2,16,1,10,16,10,16] = [] ∧
    prefixPredecessors [2,5,12,9,1,4,3,3] = [[1,2,16,4,0,12,1,1],[1,2,16,9,0,2,1,11],[11,3,9,0,1,3,0,3],[11,3,9,0,1,3,0,12],[11,3,9,0,1,12,0,3],[11,3,9,0,1,12,0,12],[11,3,9,0,1,12,9,12],[11,3,9,0,10,3,0,3],[11,3,9,0,10,3,0,12],[11,3,9,0,10,12,0,3],[11,3,9,0,10,12,0,12],[11,3,9,0,10,12,9,12],[11,3,18,0,1,3,0,3],[11,3,18,0,1,3,0,12],[11,3,18,0,1,12,0,3],[11,3,18,0,1,12,0,12],[11,3,18,0,1,12,9,12],[11,3,18,0,10,3,0,3],[11,3,18,0,10,3,0,12],[11,3,18,0,10,12,0,3],[11,3,18,0,10,12,0,12],[11,3,18,0,10,12,9,12],[11,3,18,9,10,3,0,3],[11,3,18,9,10,3,0,12],[11,3,18,9,10,12,0,3],[11,3,18,9,10,12,0,12],[11,3,18,9,10,12,9,12],[11,12,18,0,1,3,0,3],[11,12,18,0,1,3,0,12],[11,12,18,0,1,12,0,3],[11,12,18,0,1,12,0,12],[11,12,18,0,1,12,9,12],[11,12,18,0,10,3,0,3],[11,12,18,0,10,3,0,12],[11,12,18,0,10,12,0,3],[11,12,18,0,10,12,0,12],[11,12,18,0,10,12,9,12],[11,12,18,9,10,3,0,3],[11,12,18,9,10,3,0,12],[11,12,18,9,10,12,0,3],[11,12,18,9,10,12,0,12],[11,12,18,9,10,12,9,12]] ∧
    prefixPredecessors [11,3,9,0,1,3,0,3] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,0,12] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,0,3] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,0,12] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,9,12] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,0,3] = [] := by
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
    prefixPredecessors [11,3,9,0,10,3,0,12] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,0,3] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,0,12] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,9,12] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,0,3] = [[5,11,18,9,10,1,0,1]] ∧
    prefixPredecessors [11,3,18,0,1,3,0,12] = [[5,11,18,9,10,1,0,6]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,6] = [[2,15,18,14,4,10,9,12]] ∧
    prefixPredecessors [11,3,18,0,1,12,0,3] = [[5,11,18,9,10,5,10,1]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,1] = [[2,15,18,14,4,12,14,10]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,10] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,0,12] = [[5,11,18,9,10,5,10,5]] ∧
    prefixPredecessors [11,3,18,0,1,12,9,12] = [[5,11,18,9,10,5,9,16],[5,11,18,9,10,5,14,15]] ∧
    prefixPredecessors [5,11,18,9,10,5,9,16] = [[2,15,18,14,4,12,14,7]] ∧
    prefixPredecessors [11,3,18,0,10,3,0,3] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,0,12] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,0,3] = [[5,11,18,9,14,15,9,11]] ∧
    prefixPredecessors [5,11,18,9,14,15,9,11] = [[2,15,18,14,6,17,14,5]] ∧
    prefixPredecessors [2,15,18,14,6,17,14,5] = [] ∧
    prefixPredecessors [11,3,18,0,10,12,0,12] = [[5,11,18,9,14,15,9,15]] ∧
    prefixPredecessors [11,3,18,0,10,12,9,12] = [[5,11,18,9,14,15,14,5]] ∧
    prefixPredecessors [11,3,18,9,10,3,0,3] = [[5,11,18,14,4,11,9,11]] ∧
    prefixPredecessors [5,11,18,14,4,11,9,11] = [[2,15,18,16,11,15,4,5],[2,15,18,16,11,15,9,5]] ∧
    prefixPredecessors [2,15,18,16,11,15,9,5] = [] ∧
    prefixPredecessors [11,3,18,9,10,3,0,12] = [[5,11,18,14,4,11,9,15]] ∧
    prefixPredecessors [11,3,18,9,10,12,0,3] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,0,12] = [] ∧
    prefixPredecessors [11,3,18,9,10,12,9,12] = [[5,11,18,14,4,16,4,6],[5,11,18,14,4,16,9,5]] ∧
    prefixPredecessors [5,11,18,14,4,16,4,6] = [[2,15,18,16,11,17,11,12]] ∧
    prefixPredecessors [11,12,18,0,1,3,0,3] = [[5,16,8,10,0,1,10,1]] ∧
    prefixPredecessors [5,16,8,10,0,1,10,1] = [] ∧
    prefixPredecessors [11,12,18,0,1,3,0,12] = [[5,16,8,10,0,1,10,5]] ∧
    prefixPredecessors [11,12,18,0,1,12,0,3] = [[5,16,8,10,0,6,0,1]] := by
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
    prefixPredecessors [11,12,18,0,1,12,0,12] = [[5,16,8,10,0,6,0,6]] ∧
    prefixPredecessors [5,16,8,10,0,6,0,6] = [] ∧
    prefixPredecessors [11,12,18,0,1,12,9,12] = [[5,16,8,10,0,6,4,16]] ∧
    prefixPredecessors [5,16,8,10,0,6,4,16] = [] ∧
    prefixPredecessors [11,12,18,0,10,3,0,3] = [[5,16,8,10,4,11,9,11]] ∧
    prefixPredecessors [5,16,8,10,4,11,9,11] = [[2,18,3,15,1,15,14,5]] ∧
    prefixPredecessors [2,18,3,15,1,15,14,5] = [[1,9,1,17,10,7,7,2]] ∧
    prefixPredecessors [11,12,18,0,10,3,0,12] = [[5,16,8,10,4,11,9,15]] ∧
    prefixPredecessors [11,12,18,0,10,12,0,3] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,0,12] = [] ∧
    prefixPredecessors [11,12,18,0,10,12,9,12] = [[5,16,8,10,4,16,4,6],[5,16,8,10,4,16,9,5]] ∧
    prefixPredecessors [5,16,8,10,4,16,4,6] = [[2,18,3,15,1,18,1,13]] ∧
    prefixPredecessors [2,18,3,15,1,18,1,13] = [[1,9,1,17,10,8,10,16]] ∧
    prefixPredecessors [1,9,1,17,10,8,10,16] = [] ∧
    prefixPredecessors [11,12,18,9,10,3,0,3] = [[5,16,8,9,15,1,0,1]] ∧
    prefixPredecessors [11,12,18,9,10,3,0,12] = [[5,16,8,9,15,1,0,6]] ∧
    prefixPredecessors [5,16,8,9,15,1,0,6] = [[2,18,3,14,17,0,0,3]] ∧
    prefixPredecessors [2,18,3,14,17,0,0,3] = [[1,9,1,17,8,0,0,1]] ∧
    prefixPredecessors [11,12,18,9,10,12,0,3] = [[5,16,8,9,15,5,10,1],[5,16,8,14,14,15,9,11]] ∧
    prefixPredecessors [5,16,8,9,15,5,10,1] = [[2,18,3,9,17,12,4,10],[2,18,3,14,17,2,5,0]] ∧
    prefixPredecessors [5,16,8,14,14,15,9,11] = [[2,18,3,17,6,17,14,5]] ∧
    prefixPredecessors [2,18,3,17,6,17,14,5] = [[1,9,1,18,12,18,6,12]] ∧
    prefixPredecessors [11,12,18,9,10,12,0,12] = [[5,16,8,9,15,5,10,5],[5,16,8,14,14,15,9,15]] ∧
    prefixPredecessors [11,12,18,9,10,12,9,12] = [[5,16,8,9,15,5,9,16],[5,16,8,9,15,5,14,15],[5,16,8,14,14,15,14,5]] ∧
    prefixPredecessors [5,16,8,9,15,5,9,16] = [[2,18,3,9,17,12,4,8],[2,18,3,9,17,12,9,7],[2,18,3,14,17,2,4,18]] ∧
    prefixPredecessors [2,18,3,9,17,12,4,8] = [[1,9,1,9,18,15,11,13],[1,9,1,14,18,5,12,3]] ∧
    prefixPredecessors [2,18,3,14,17,2,4,18] = [[1,9,1,17,8,1,2,9]] ∧
    prefixPredecessors [1,9,1,17,8,1,2,9] = [] ∧
    prefixPredecessors [4,11,9,8,13,7,16,7] = [[2,5,9,14,6,3,18,3],[2,5,14,13,16,3,8,3]] ∧
    prefixPredecessors [2,5,9,14,6,3,18,3] = [[1,2,9,17,2,11,18,11],[1,2,14,16,12,11,8,11]] ∧
    prefixPredecessors [1,2,9,17,2,11,18,11] = [] ∧
    prefixPredecessors [1,2,14,16,12,11,8,11] = [] := by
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
    prefixPredecessors [2,5,14,13,16,3,8,3] = [[1,2,17,6,8,1,14,1]] ∧
    prefixPredecessors [1,2,17,6,8,1,14,1] = [] ∧
    prefixPredecessors [9,2,14,17,16,16,2,15] = [[4,11,6,18,17,17,10,17]] ∧
    prefixPredecessors [4,11,6,18,17,17,10,17] = [[2,5,13,8,18,18,4,18]] ∧
    prefixPredecessors [2,5,13,8,18,18,4,18] = [[1,2,16,13,18,18,11,18]] ∧
    prefixPredecessors [18,5,9,16,14,13,15,2] = [[9,2,9,18,6,16,17,0],[9,2,14,17,16,16,7,1]] ∧
    prefixPredecessors [9,2,9,18,6,16,17,0] = [[4,11,4,9,3,8,8,10],[4,11,9,8,13,7,18,9]] ∧
    prefixPredecessors [4,11,4,9,3,8,8,10] = [[2,5,12,4,1,14,3,15],[2,5,12,9,1,4,4,5]] ∧
    prefixPredecessors [2,5,12,4,1,14,3,15] = [[1,2,16,1,10,16,11,7]] ∧
    prefixPredecessors [1,2,16,1,10,16,11,7] = [] ∧
    prefixPredecessors [2,5,12,9,1,4,4,5] = [[1,2,16,4,0,12,1,12],[1,2,16,9,0,2,2,2],[11,3,9,0,1,3,1,4],[11,3,9,0,1,3,1,13],[11,3,9,0,1,3,10,4],[11,3,9,0,1,3,10,13],[11,3,9,0,1,12,1,4],[11,3,9,0,1,12,1,13],[11,3,9,0,1,12,10,4],[11,3,9,0,1,12,10,13],[11,3,9,0,10,3,1,4],[11,3,9,0,10,3,1,13],[11,3,9,0,10,3,10,4],[11,3,9,0,10,3,10,13],[11,3,9,0,10,12,1,4],[11,3,9,0,10,12,1,13],[11,3,9,0,10,12,10,4],[11,3,9,0,10,12,10,13],[11,3,18,0,1,3,1,4],[11,3,18,0,1,3,1,13],[11,3,18,0,1,3,10,4],[11,3,18,0,1,3,10,13],[11,3,18,0,1,12,1,4],[11,3,18,0,1,12,1,13],[11,3,18,0,1,12,10,4],[11,3,18,0,1,12,10,13],[11,3,18,0,10,3,1,4],[11,3,18,0,10,3,1,13],[11,3,18,0,10,3,10,4],[11,3,18,0,10,3,10,13],[11,3,18,0,10,12,1,4],[11,3,18,0,10,12,1,13],[11,3,18,0,10,12,10,4],[11,3,18,0,10,12,10,13],[11,3,18,9,10,3,1,4],[11,3,18,9,10,3,1,13],[11,3,18,9,10,3,10,4],[11,3,18,9,10,3,10,13],[11,3,18,9,10,12,1,4],[11,3,18,9,10,12,1,13],[11,3,18,9,10,12,10,4],[11,3,18,9,10,12,10,13],[11,12,18,0,1,3,1,4],[11,12,18,0,1,3,1,13],[11,12,18,0,1,3,10,4],[11,12,18,0,1,3,10,13],[11,12,18,0,1,12,1,4],[11,12,18,0,1,12,1,13],[11,12,18,0,1,12,10,4],[11,12,18,0,1,12,10,13],[11,12,18,0,10,3,1,4],[11,12,18,0,10,3,1,13],[11,12,18,0,10,3,10,4],[11,12,18,0,10,3,10,13],[11,12,18,0,10,12,1,4],[11,12,18,0,10,12,1,13],[11,12,18,0,10,12,10,4],[11,12,18,0,10,12,10,13],[11,12,18,9,10,3,1,4],[11,12,18,9,10,3,1,13],[11,12,18,9,10,3,10,4],[11,12,18,9,10,3,10,13],[11,12,18,9,10,12,1,4],[11,12,18,9,10,12,1,13],[11,12,18,9,10,12,10,4],[11,12,18,9,10,12,10,13]] ∧
    prefixPredecessors [1,2,16,4,0,12,1,12] = [] ∧
    prefixPredecessors [1,2,16,9,0,2,2,2] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,1,4] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,1,13] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,10,4] = [] ∧
    prefixPredecessors [11,3,9,0,1,3,10,13] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,1,4] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,1,13] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,10,4] = [] ∧
    prefixPredecessors [11,3,9,0,1,12,10,13] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,1,4] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,1,13] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,10,4] = [] ∧
    prefixPredecessors [11,3,9,0,10,3,10,13] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,1,4] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,1,13] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,10,4] = [] ∧
    prefixPredecessors [11,3,9,0,10,12,10,13] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,1,4] = [[5,11,18,9,10,1,0,12]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,12] = [[2,15,18,14,4,10,9,15]] ∧
    prefixPredecessors [2,15,18,14,4,10,9,15] = [] := by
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
    prefixPredecessors [11,3,18,0,1,3,1,13] = [[5,11,18,9,10,1,0,16]] ∧
    prefixPredecessors [5,11,18,9,10,1,0,16] = [[2,15,18,14,4,10,9,17]] ∧
    prefixPredecessors [2,15,18,14,4,10,9,17] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,10,4] = [[5,11,18,9,10,1,5,2]] ∧
    prefixPredecessors [5,11,18,9,10,1,5,2] = [[2,15,18,14,4,10,12,0]] ∧
    prefixPredecessors [2,15,18,14,4,10,12,0] = [] ∧
    prefixPredecessors [11,3,18,0,1,3,10,13] = [[5,11,18,9,10,1,5,6]] ∧
    prefixPredecessors [5,11,18,9,10,1,5,6] = [[2,15,18,14,4,10,12,2]] ∧
    prefixPredecessors [2,15,18,14,4,10,12,2] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,1,4] = [[5,11,18,9,10,5,10,11]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,11] = [[2,15,18,14,4,12,14,15]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,15] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,1,13] = [[5,11,18,9,10,5,10,16]] ∧
    prefixPredecessors [5,11,18,9,10,5,10,16] = [[2,15,18,14,4,12,14,17]] ∧
    prefixPredecessors [2,15,18,14,4,12,14,17] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,10,4] = [[5,11,18,9,10,5,15,1]] ∧
    prefixPredecessors [5,11,18,9,10,5,15,1] = [[2,15,18,14,4,12,17,0]] ∧
    prefixPredecessors [2,15,18,14,4,12,17,0] = [] ∧
    prefixPredecessors [11,3,18,0,1,12,10,13] = [[5,11,18,9,10,5,15,6]] ∧
    prefixPredecessors [5,11,18,9,10,5,15,6] = [[2,15,18,14,4,12,17,2]] ∧
    prefixPredecessors [2,15,18,14,4,12,17,2] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,1,4] = [[5,11,18,9,14,11,0,2]] ∧
    prefixPredecessors [5,11,18,9,14,11,0,2] = [[2,15,18,14,6,15,9,10]] ∧
    prefixPredecessors [2,15,18,14,6,15,9,10] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,1,13] = [[5,11,18,9,14,11,0,6]] ∧
    prefixPredecessors [5,11,18,9,14,11,0,6] = [[2,15,18,14,6,15,9,12]] ∧
    prefixPredecessors [2,15,18,14,6,15,9,12] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,10,4] = [[5,11,18,9,14,11,4,12]] ∧
    prefixPredecessors [5,11,18,9,14,11,4,12] = [[2,15,18,14,6,15,11,15]] ∧
    prefixPredecessors [2,15,18,14,6,15,11,15] = [] ∧
    prefixPredecessors [11,3,18,0,10,3,10,13] = [[5,11,18,9,14,11,4,16]] ∧
    prefixPredecessors [5,11,18,9,14,11,4,16] = [[2,15,18,14,6,15,11,17]] := by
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

#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows06.rows_15

end Actual196CommonHeadEighteenThirdSavedRows06
