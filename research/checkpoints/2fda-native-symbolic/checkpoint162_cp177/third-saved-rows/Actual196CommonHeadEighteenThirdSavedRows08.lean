import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows08

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [11,6,16,15,1,8,13,2] = [[5,13,7,17,10,3,16,10]] ∧
    prefixPredecessors [5,13,7,17,10,3,16,10] = [[2,16,13,8,5,1,18,4]] ∧
    prefixPredecessors [2,16,13,8,5,1,18,4] = [] ∧
    prefixPredecessors [11,6,16,15,1,8,13,11] = [[5,13,7,17,10,3,16,15]] ∧
    prefixPredecessors [5,13,7,17,10,3,16,15] = [[2,16,13,8,5,1,18,7]] ∧
    prefixPredecessors [2,16,13,8,5,1,18,7] = [] ∧
    prefixPredecessors [11,6,16,15,1,17,4,2] = [[5,13,7,17,10,8,2,1]] ∧
    prefixPredecessors [5,13,7,17,10,8,2,1] = [[2,16,13,8,5,4,1,0]] ∧
    prefixPredecessors [2,16,13,8,5,4,1,0] = [[1,8,6,14,2,2,0,10]] ∧
    prefixPredecessors [1,8,6,14,2,2,0,10] = [] ∧
    prefixPredecessors [11,6,16,15,1,17,4,11] = [[5,13,7,17,10,8,2,5]] ∧
    prefixPredecessors [5,13,7,17,10,8,2,5] = [[2,16,13,8,5,4,1,2]] ∧
    prefixPredecessors [2,16,13,8,5,4,1,2] = [[1,8,6,14,2,2,0,11]] ∧
    prefixPredecessors [1,8,6,14,2,2,0,11] = [] ∧
    prefixPredecessors [11,6,16,15,1,17,13,2] = [[5,13,7,17,10,8,6,11]] ∧
    prefixPredecessors [5,13,7,17,10,8,6,11] = [[2,16,13,8,5,4,3,5],[14,17,9,7,3,5,1,9],[14,17,9,7,3,14,1,9],[14,17,9,7,12,5,1,9],[14,17,9,7,12,14,1,9]] ∧
    prefixPredecessors [2,16,13,8,5,4,3,5] = [[1,8,6,14,2,2,1,12]] ∧
    prefixPredecessors [1,8,6,14,2,2,1,12] = [] ∧
    prefixPredecessors [14,17,9,7,3,5,1,9] = [[7,8,9,13,11,2,0,9],[7,8,9,13,11,2,0,14],[7,8,14,13,1,2,10,14]] ∧
    prefixPredecessors [7,8,9,13,11,2,0,9] = [[3,14,4,6,15,10,9,14]] ∧
    prefixPredecessors [3,14,4,6,15,10,9,14] = [[1,17,1,13,7,5,4,17]] ∧
    prefixPredecessors [1,17,1,13,7,5,4,17] = [] ∧
    prefixPredecessors [7,8,9,13,11,2,0,14] = [[3,14,4,6,15,10,9,16]] ∧
    prefixPredecessors [3,14,4,6,15,10,9,16] = [[1,17,1,13,7,5,4,18]] ∧
    prefixPredecessors [1,17,1,13,7,5,4,18] = [] ∧
    prefixPredecessors [7,8,14,13,1,2,10,14] = [[3,14,6,16,10,0,15,6]] ∧
    prefixPredecessors [3,14,6,16,10,0,15,6] = [[1,17,2,18,4,10,7,3]] ∧
    prefixPredecessors [1,17,2,18,4,10,7,3] = [] ∧
    prefixPredecessors [14,17,9,7,3,14,1,9] = [[7,8,9,13,11,6,10,14],[7,8,14,13,1,7,0,9],[7,8,14,13,1,7,0,14]] ∧
    prefixPredecessors [7,8,9,13,11,6,10,14] = [[3,14,4,6,15,12,14,16],[3,14,9,6,5,13,4,17]] ∧
    prefixPredecessors [3,14,4,6,15,12,14,16] = [[1,17,1,13,7,6,7,8]] ∧
    prefixPredecessors [1,17,1,13,7,6,7,8] = [] := by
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
    prefixPredecessors [3,14,9,6,5,13,4,17] = [[1,17,4,3,2,16,11,18],[1,17,9,2,12,16,1,18]] ∧
    prefixPredecessors [1,17,4,3,2,16,11,18] = [] ∧
    prefixPredecessors [1,17,9,2,12,16,1,18] = [] ∧
    prefixPredecessors [7,8,14,13,1,7,0,9] = [[3,14,6,16,10,3,0,4]] ∧
    prefixPredecessors [3,14,6,16,10,3,0,4] = [[1,17,2,18,4,11,9,11]] ∧
    prefixPredecessors [1,17,2,18,4,11,9,11] = [] ∧
    prefixPredecessors [7,8,14,13,1,7,0,14] = [[3,14,6,16,10,3,0,7]] ∧
    prefixPredecessors [3,14,6,16,10,3,0,7] = [[1,17,2,18,4,11,9,13]] ∧
    prefixPredecessors [1,17,2,18,4,11,9,13] = [] ∧
    prefixPredecessors [14,17,9,7,12,5,1,9] = [[7,8,9,13,15,12,0,4],[7,8,14,13,5,12,10,4],[7,8,14,13,5,12,10,9]] ∧
    prefixPredecessors [7,8,9,13,15,12,0,4] = [[3,14,4,6,17,15,9,11]] ∧
    prefixPredecessors [3,14,4,6,17,15,9,11] = [[1,17,1,13,8,7,9,15],[1,17,1,13,8,7,14,15]] ∧
    prefixPredecessors [1,17,1,13,8,7,9,15] = [] ∧
    prefixPredecessors [1,17,1,13,8,7,14,15] = [] ∧
    prefixPredecessors [7,8,14,13,5,12,10,4] = [[3,14,6,16,12,5,15,1]] ∧
    prefixPredecessors [3,14,6,16,12,5,15,1] = [[1,17,2,18,5,12,17,0]] ∧
    prefixPredecessors [1,17,2,18,5,12,17,0] = [] ∧
    prefixPredecessors [7,8,14,13,5,12,10,9] = [[3,14,6,16,12,5,15,4],[3,14,6,16,12,5,15,9]] ∧
    prefixPredecessors [3,14,6,16,12,5,15,4] = [[1,17,2,18,5,12,17,1]] ∧
    prefixPredecessors [1,17,2,18,5,12,17,1] = [] ∧
    prefixPredecessors [3,14,6,16,12,5,15,9] = [[1,17,2,18,5,12,17,4],[1,17,2,18,5,12,17,9]] ∧
    prefixPredecessors [1,17,2,18,5,12,17,4] = [] ∧
    prefixPredecessors [1,17,2,18,5,12,17,9] = [] ∧
    prefixPredecessors [14,17,9,7,12,14,1,9] = [[7,8,9,13,15,16,10,4],[7,8,9,13,15,16,10,9],[7,8,14,13,5,17,0,4]] ∧
    prefixPredecessors [7,8,9,13,15,16,10,4] = [[3,14,4,6,17,17,14,11],[3,14,9,6,7,18,4,12]] ∧
    prefixPredecessors [3,14,4,6,17,17,14,11] = [[1,17,1,13,8,8,17,5]] ∧
    prefixPredecessors [1,17,1,13,8,8,17,5] = [] ∧
    prefixPredecessors [3,14,9,6,7,18,4,12] = [[1,17,9,2,13,18,11,15]] ∧
    prefixPredecessors [1,17,9,2,13,18,11,15] = [] ∧
    prefixPredecessors [7,8,9,13,15,16,10,9] = [[3,14,4,6,17,17,14,14],[3,14,9,6,7,18,4,9],[3,14,9,6,7,18,4,14]] ∧
    prefixPredecessors [3,14,4,6,17,17,14,14] = [[1,17,1,13,8,8,17,6]] ∧
    prefixPredecessors [1,17,1,13,8,8,17,6] = [] := by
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
    prefixPredecessors [3,14,9,6,7,18,4,9] = [[1,17,9,2,13,18,11,14]] ∧
    prefixPredecessors [1,17,9,2,13,18,11,14] = [] ∧
    prefixPredecessors [3,14,9,6,7,18,4,14] = [[1,17,9,2,13,18,11,16]] ∧
    prefixPredecessors [1,17,9,2,13,18,11,16] = [] ∧
    prefixPredecessors [7,8,14,13,5,17,0,4] = [[3,14,6,16,12,8,0,2]] ∧
    prefixPredecessors [3,14,6,16,12,8,0,2] = [] ∧
    prefixPredecessors [11,6,16,15,1,17,13,11] = [[5,13,7,17,10,8,6,15]] ∧
    prefixPredecessors [5,13,7,17,10,8,6,15] = [[2,16,13,8,5,4,3,7]] ∧
    prefixPredecessors [2,16,13,8,5,4,3,7] = [[1,8,6,14,2,2,1,13]] ∧
    prefixPredecessors [1,8,6,14,2,2,1,13] = [] ∧
    prefixPredecessors [11,6,16,15,10,8,4,2] = [[5,13,7,17,14,13,11,10]] ∧
    prefixPredecessors [5,13,7,17,14,13,11,10] = [[2,16,13,8,7,6,15,14],[14,17,9,7,7,6,5,5],[14,17,9,7,7,6,5,14],[14,17,9,7,7,6,14,5],[14,17,9,7,7,6,14,14],[14,17,9,7,7,15,5,5],[14,17,9,7,7,15,5,14],[14,17,9,7,7,15,14,5],[14,17,9,7,7,15,14,14],[14,17,9,7,16,6,5,5],[14,17,9,7,16,6,5,14],[14,17,9,7,16,6,14,5],[14,17,9,7,16,6,14,14],[14,17,9,7,16,15,5,5],[14,17,9,7,16,15,5,14],[14,17,9,7,16,15,14,5],[14,17,9,7,16,15,14,14]] ∧
    prefixPredecessors [2,16,13,8,7,6,15,14] = [[1,8,6,14,3,3,7,17]] ∧
    prefixPredecessors [1,8,6,14,3,3,7,17] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,5,5] = [[7,8,9,13,13,2,12,12],[7,8,14,13,3,3,2,12]] ∧
    prefixPredecessors [7,8,9,13,13,2,12,12] = [[3,14,4,6,16,10,15,15],[3,14,9,6,6,11,5,16]] ∧
    prefixPredecessors [3,14,4,6,16,10,15,15] = [[1,17,1,13,7,15,7,7]] ∧
    prefixPredecessors [1,17,1,13,7,15,7,7] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,5,16] = [[1,17,4,3,3,5,12,17],[1,17,9,2,13,5,2,18]] ∧
    prefixPredecessors [1,17,4,3,3,5,12,17] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,2,18] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,2,12] = [[3,14,6,16,11,1,1,6]] ∧
    prefixPredecessors [3,14,6,16,11,1,1,6] = [[1,17,2,18,5,0,10,12]] ∧
    prefixPredecessors [1,17,2,18,5,0,10,12] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,5,14] = [[7,8,9,13,13,2,12,16],[7,8,14,13,3,3,2,17]] ∧
    prefixPredecessors [7,8,9,13,13,2,12,16] = [[3,14,4,6,16,10,15,17],[3,14,9,6,6,11,5,18]] ∧
    prefixPredecessors [3,14,4,6,16,10,15,17] = [[1,17,1,13,7,15,7,8]] ∧
    prefixPredecessors [1,17,1,13,7,15,7,8] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,5,18] = [[1,17,4,3,3,5,12,18]] ∧
    prefixPredecessors [1,17,4,3,3,5,12,18] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,2,17] = [[3,14,6,16,11,1,1,8]] ∧
    prefixPredecessors [3,14,6,16,11,1,1,8] = [[1,17,2,18,5,0,10,13]] := by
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
    prefixPredecessors [1,17,2,18,5,0,10,13] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,14,5] = [[7,8,9,13,13,2,17,2],[7,8,14,13,3,3,7,2]] ∧
    prefixPredecessors [7,8,9,13,13,2,17,2] = [[3,14,4,6,16,10,18,0],[3,14,9,6,6,11,8,1]] ∧
    prefixPredecessors [3,14,4,6,16,10,18,0] = [[1,17,1,13,7,15,8,10]] ∧
    prefixPredecessors [1,17,1,13,7,15,8,10] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,8,1] = [[1,17,4,3,3,5,14,0],[1,17,9,2,13,5,4,0]] ∧
    prefixPredecessors [1,17,4,3,3,5,14,0] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,4,0] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,7,2] = [[3,14,6,16,11,1,3,11]] ∧
    prefixPredecessors [3,14,6,16,11,1,3,11] = [[1,17,2,18,5,0,11,15]] ∧
    prefixPredecessors [1,17,2,18,5,0,11,15] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,14,14] = [[7,8,9,13,13,2,17,6],[7,8,14,13,3,3,7,7]] ∧
    prefixPredecessors [7,8,9,13,13,2,17,6] = [[3,14,4,6,16,10,18,2],[3,14,9,6,6,11,8,3]] ∧
    prefixPredecessors [3,14,4,6,16,10,18,2] = [[1,17,1,13,7,15,8,11]] ∧
    prefixPredecessors [1,17,1,13,7,15,8,11] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,8,3] = [[1,17,4,3,3,5,14,1],[1,17,9,2,13,5,4,1]] ∧
    prefixPredecessors [1,17,4,3,3,5,14,1] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,4,1] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,7,7] = [[3,14,6,16,11,1,3,13]] ∧
    prefixPredecessors [3,14,6,16,11,1,3,13] = [[1,17,2,18,5,0,11,16]] ∧
    prefixPredecessors [1,17,2,18,5,0,11,16] = [] ∧
    prefixPredecessors [14,17,9,7,7,15,5,5] = [[7,8,9,13,13,7,2,12],[7,8,14,13,3,7,12,12]] ∧
    prefixPredecessors [7,8,9,13,13,7,2,12] = [[3,14,4,6,16,13,0,16],[3,14,9,6,6,13,10,15]] ∧
    prefixPredecessors [3,14,4,6,16,13,0,16] = [[1,17,1,13,7,16,9,17]] ∧
    prefixPredecessors [1,17,1,13,7,16,9,17] = [] ∧
    prefixPredecessors [3,14,9,6,6,13,10,15] = [[1,17,4,3,3,6,15,7],[1,17,9,2,13,6,5,7]] ∧
    prefixPredecessors [1,17,4,3,3,6,15,7] = [] ∧
    prefixPredecessors [1,17,9,2,13,6,5,7] = [] ∧
    prefixPredecessors [7,8,14,13,3,7,12,12] = [[3,14,6,16,11,3,6,6]] ∧
    prefixPredecessors [3,14,6,16,11,3,6,6] = [[1,17,2,18,5,1,13,2]] ∧
    prefixPredecessors [1,17,2,18,5,1,13,2] = [] ∧
    prefixPredecessors [14,17,9,7,7,15,5,14] = [[7,8,9,13,13,7,2,17],[7,8,14,13,3,7,12,16]] := by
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
    prefixPredecessors [7,8,9,13,13,7,2,17] = [[3,14,4,6,16,13,0,18],[3,14,9,6,6,13,10,18]] ∧
    prefixPredecessors [3,14,4,6,16,13,0,18] = [[1,17,1,13,7,16,9,18]] ∧
    prefixPredecessors [1,17,1,13,7,16,9,18] = [] ∧
    prefixPredecessors [3,14,9,6,6,13,10,18] = [[1,17,4,3,3,6,15,8],[1,17,9,2,13,6,5,9]] ∧
    prefixPredecessors [1,17,4,3,3,6,15,8] = [] ∧
    prefixPredecessors [1,17,9,2,13,6,5,9] = [] ∧
    prefixPredecessors [7,8,14,13,3,7,12,16] = [[3,14,6,16,11,3,6,8]] ∧
    prefixPredecessors [3,14,6,16,11,3,6,8] = [[1,17,2,18,5,1,13,3]] ∧
    prefixPredecessors [1,17,2,18,5,1,13,3] = [] ∧
    prefixPredecessors [14,17,9,7,7,15,14,5] = [[7,8,9,13,13,7,7,2],[7,8,14,13,3,7,17,2]] ∧
    prefixPredecessors [7,8,9,13,13,7,7,2] = [[3,14,4,6,16,13,3,1],[3,14,9,6,6,13,13,0]] ∧
    prefixPredecessors [3,14,4,6,16,13,3,1] = [[1,17,1,13,7,16,11,0]] ∧
    prefixPredecessors [1,17,1,13,7,16,11,0] = [] ∧
    prefixPredecessors [3,14,9,6,6,13,13,0] = [[1,17,4,3,3,6,16,9],[1,17,9,2,13,6,6,10]] ∧
    prefixPredecessors [1,17,4,3,3,6,16,9] = [] ∧
    prefixPredecessors [1,17,9,2,13,6,6,10] = [] ∧
    prefixPredecessors [7,8,14,13,3,7,17,2] = [[3,14,6,16,11,3,8,11]] ∧
    prefixPredecessors [3,14,6,16,11,3,8,11] = [[1,17,2,18,5,1,14,5]] ∧
    prefixPredecessors [1,17,2,18,5,1,14,5] = [] ∧
    prefixPredecessors [14,17,9,7,7,15,14,14] = [[7,8,9,13,13,7,7,7],[7,8,14,13,3,7,17,6]] ∧
    prefixPredecessors [7,8,9,13,13,7,7,7] = [[3,14,4,6,16,13,3,3],[3,14,9,6,6,13,13,3]] ∧
    prefixPredecessors [3,14,4,6,16,13,3,3] = [[1,17,1,13,7,16,11,1]] ∧
    prefixPredecessors [1,17,1,13,7,16,11,1] = [] ∧
    prefixPredecessors [3,14,9,6,6,13,13,3] = [[1,17,4,3,3,6,16,11],[1,17,9,2,13,6,6,11]] ∧
    prefixPredecessors [1,17,4,3,3,6,16,11] = [] ∧
    prefixPredecessors [1,17,9,2,13,6,6,11] = [] ∧
    prefixPredecessors [7,8,14,13,3,7,17,6] = [[3,14,6,16,11,3,8,13]] ∧
    prefixPredecessors [3,14,6,16,11,3,8,13] = [[1,17,2,18,5,1,14,6]] ∧
    prefixPredecessors [1,17,2,18,5,1,14,6] = [] ∧
    prefixPredecessors [14,17,9,7,16,6,5,5] = [[7,8,9,13,17,12,12,2],[7,8,14,13,7,13,2,2]] ∧
    prefixPredecessors [7,8,9,13,17,12,12,2] = [[3,14,4,6,18,15,15,10],[3,14,9,6,8,16,5,11]] ∧
    prefixPredecessors [3,14,4,6,18,15,15,10] = [[1,17,1,13,8,17,17,4]] := by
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
    prefixPredecessors [1,17,1,13,8,17,17,4] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,5,11] = [[1,17,4,3,4,8,2,15],[1,17,9,2,14,7,12,15]] ∧
    prefixPredecessors [1,17,4,3,4,8,2,15] = [] ∧
    prefixPredecessors [1,17,9,2,14,7,12,15] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,2,2] = [[3,14,6,16,13,6,1,1]] ∧
    prefixPredecessors [3,14,6,16,13,6,1,1] = [[1,17,2,18,6,3,0,10]] ∧
    prefixPredecessors [1,17,2,18,6,3,0,10] = [] ∧
    prefixPredecessors [14,17,9,7,16,6,5,14] = [[7,8,9,13,17,12,12,6],[7,8,14,13,7,13,2,7]] ∧
    prefixPredecessors [7,8,9,13,17,12,12,6] = [[3,14,4,6,18,15,15,12],[3,14,9,6,8,16,5,13]] ∧
    prefixPredecessors [3,14,4,6,18,15,15,12] = [[1,17,1,13,8,17,17,5]] ∧
    prefixPredecessors [1,17,1,13,8,17,17,5] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,5,13] = [[1,17,4,3,4,8,2,16],[1,17,9,2,14,7,12,16]] ∧
    prefixPredecessors [1,17,4,3,4,8,2,16] = [] ∧
    prefixPredecessors [1,17,9,2,14,7,12,16] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,2,7] = [[3,14,6,16,13,6,1,3]] ∧
    prefixPredecessors [3,14,6,16,13,6,1,3] = [[1,17,2,18,6,3,0,11]] ∧
    prefixPredecessors [1,17,2,18,6,3,0,11] = [] ∧
    prefixPredecessors [14,17,9,7,16,6,14,5] = [[7,8,9,13,17,12,16,12],[7,8,14,13,7,13,6,12]] ∧
    prefixPredecessors [7,8,9,13,17,12,16,12] = [[3,14,4,6,18,15,17,15],[3,14,9,6,8,16,7,16]] ∧
    prefixPredecessors [3,14,4,6,18,15,17,15] = [[1,17,1,13,8,17,18,7]] ∧
    prefixPredecessors [1,17,1,13,8,17,18,7] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,7,16] = [[1,17,4,3,4,8,3,18],[1,17,9,2,14,7,13,17]] ∧
    prefixPredecessors [1,17,4,3,4,8,3,18] = [] ∧
    prefixPredecessors [1,17,9,2,14,7,13,17] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,6,12] = [[3,14,6,16,13,6,3,6]] ∧
    prefixPredecessors [3,14,6,16,13,6,3,6] = [[1,17,2,18,6,3,1,13]] ∧
    prefixPredecessors [1,17,2,18,6,3,1,13] = [] ∧
    prefixPredecessors [14,17,9,7,16,6,14,14] = [[7,8,9,13,17,12,16,16],[7,8,14,13,7,13,6,17]] ∧
    prefixPredecessors [7,8,9,13,17,12,16,16] = [[3,14,4,6,18,15,17,17],[3,14,9,6,8,16,7,18]] ∧
    prefixPredecessors [3,14,4,6,18,15,17,17] = [[1,17,1,13,8,17,18,8]] ∧
    prefixPredecessors [1,17,1,13,8,17,18,8] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,7,18] = [[1,17,9,2,14,7,13,18]] := by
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
    prefixPredecessors [1,17,9,2,14,7,13,18] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,6,17] = [[3,14,6,16,13,6,3,8]] ∧
    prefixPredecessors [3,14,6,16,13,6,3,8] = [[1,17,2,18,6,3,1,14]] ∧
    prefixPredecessors [1,17,2,18,6,3,1,14] = [] ∧
    prefixPredecessors [14,17,9,7,16,15,5,5] = [[7,8,9,13,17,17,2,2],[7,8,14,13,7,17,12,2]] ∧
    prefixPredecessors [7,8,9,13,17,17,2,2] = [[3,14,4,6,18,18,0,11],[3,14,9,6,8,18,10,10]] ∧
    prefixPredecessors [3,14,4,6,18,18,0,11] = [] ∧
    prefixPredecessors [3,14,9,6,8,18,10,10] = [[1,17,4,3,4,9,5,5],[1,17,9,2,14,8,15,4]] ∧
    prefixPredecessors [1,17,4,3,4,9,5,5] = [] ∧
    prefixPredecessors [1,17,9,2,14,8,15,4] = [] ∧
    prefixPredecessors [7,8,14,13,7,17,12,2] = [[3,14,6,16,13,8,6,1]] ∧
    prefixPredecessors [3,14,6,16,13,8,6,1] = [[1,17,2,18,6,4,3,0]] ∧
    prefixPredecessors [1,17,2,18,6,4,3,0] = [] ∧
    prefixPredecessors [14,17,9,7,16,15,5,14] = [[7,8,9,13,17,17,2,7],[7,8,14,13,7,17,12,6]] ∧
    prefixPredecessors [7,8,9,13,17,17,2,7] = [[3,14,4,6,18,18,0,13],[3,14,9,6,8,18,10,13]] ∧
    prefixPredecessors [3,14,4,6,18,18,0,13] = [] ∧
    prefixPredecessors [3,14,9,6,8,18,10,13] = [[1,17,4,3,4,9,5,6],[1,17,9,2,14,8,15,6]] ∧
    prefixPredecessors [1,17,4,3,4,9,5,6] = [] ∧
    prefixPredecessors [1,17,9,2,14,8,15,6] = [] ∧
    prefixPredecessors [7,8,14,13,7,17,12,6] = [[3,14,6,16,13,8,6,3]] ∧
    prefixPredecessors [3,14,6,16,13,8,6,3] = [[1,17,2,18,6,4,3,1]] ∧
    prefixPredecessors [1,17,2,18,6,4,3,1] = [] ∧
    prefixPredecessors [14,17,9,7,16,15,14,5] = [[7,8,9,13,17,17,6,12],[7,8,14,13,7,17,16,12]] ∧
    prefixPredecessors [7,8,9,13,17,17,6,12] = [[3,14,4,6,18,18,2,16],[3,14,9,6,8,18,12,15]] ∧
    prefixPredecessors [3,14,4,6,18,18,2,16] = [] ∧
    prefixPredecessors [3,14,9,6,8,18,12,15] = [[1,17,4,3,4,9,6,7],[1,17,9,2,14,8,16,7]] ∧
    prefixPredecessors [1,17,4,3,4,9,6,7] = [] ∧
    prefixPredecessors [1,17,9,2,14,8,16,7] = [] ∧
    prefixPredecessors [7,8,14,13,7,17,16,12] = [[3,14,6,16,13,8,8,6]] ∧
    prefixPredecessors [3,14,6,16,13,8,8,6] = [[1,17,2,18,6,4,4,3]] ∧
    prefixPredecessors [1,17,2,18,6,4,4,3] = [] ∧
    prefixPredecessors [14,17,9,7,16,15,14,14] = [[7,8,9,13,17,17,6,17],[7,8,14,13,7,17,16,16]] := by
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
    prefixPredecessors [7,8,9,13,17,17,6,17] = [[3,14,4,6,18,18,2,18],[3,14,9,6,8,18,12,18]] ∧
    prefixPredecessors [3,14,4,6,18,18,2,18] = [] ∧
    prefixPredecessors [3,14,9,6,8,18,12,18] = [[1,17,4,3,4,9,6,9],[1,17,9,2,14,8,16,8]] ∧
    prefixPredecessors [1,17,4,3,4,9,6,9] = [] ∧
    prefixPredecessors [1,17,9,2,14,8,16,8] = [] ∧
    prefixPredecessors [7,8,14,13,7,17,16,16] = [[3,14,6,16,13,8,8,8]] ∧
    prefixPredecessors [3,14,6,16,13,8,8,8] = [[1,17,2,18,6,4,4,4]] ∧
    prefixPredecessors [1,17,2,18,6,4,4,4] = [] ∧
    prefixPredecessors [11,6,16,15,10,8,4,11] = [[5,13,7,17,14,13,11,15]] ∧
    prefixPredecessors [5,13,7,17,14,13,11,15] = [[2,16,13,8,7,6,15,17],[14,17,9,7,7,6,5,9],[14,17,9,7,7,15,5,9],[14,17,9,7,16,6,5,9],[14,17,9,7,16,15,5,9]] ∧
    prefixPredecessors [2,16,13,8,7,6,15,17] = [[1,8,6,14,3,3,7,18]] ∧
    prefixPredecessors [1,8,6,14,3,3,7,18] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,5,9] = [[7,8,9,13,13,2,12,14],[7,8,14,13,3,3,2,9],[7,8,14,13,3,3,2,14]] ∧
    prefixPredecessors [7,8,9,13,13,2,12,14] = [[3,14,4,6,16,10,15,16],[3,14,9,6,6,11,5,17]] ∧
    prefixPredecessors [3,14,4,6,16,10,15,16] = [[1,17,1,13,7,15,7,8]] ∧
    prefixPredecessors [3,14,9,6,6,11,5,17] = [[1,17,4,3,3,5,12,18],[1,17,9,2,13,5,2,18]] ∧
    prefixPredecessors [7,8,14,13,3,3,2,9] = [[3,14,6,16,11,1,1,4]] ∧
    prefixPredecessors [3,14,6,16,11,1,1,4] = [[1,17,2,18,5,0,10,11]] ∧
    prefixPredecessors [1,17,2,18,5,0,10,11] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,2,14] = [[3,14,6,16,11,1,1,7]] ∧
    prefixPredecessors [3,14,6,16,11,1,1,7] = [[1,17,2,18,5,0,10,13]] ∧
    prefixPredecessors [14,17,9,7,7,15,5,9] = [[7,8,9,13,13,7,2,9],[7,8,9,13,13,7,2,14],[7,8,14,13,3,7,12,14]] ∧
    prefixPredecessors [7,8,9,13,13,7,2,9] = [[3,14,4,6,16,13,0,9],[3,14,4,6,16,13,0,14],[3,14,9,6,6,13,10,14]] ∧
    prefixPredecessors [3,14,4,6,16,13,0,9] = [[1,17,1,13,7,16,9,14]] ∧
    prefixPredecessors [1,17,1,13,7,16,9,14] = [] ∧
    prefixPredecessors [3,14,4,6,16,13,0,14] = [[1,17,1,13,7,16,9,16]] ∧
    prefixPredecessors [1,17,1,13,7,16,9,16] = [] ∧
    prefixPredecessors [3,14,9,6,6,13,10,14] = [[1,17,4,3,3,6,15,6],[1,17,9,2,13,6,5,7]] ∧
    prefixPredecessors [1,17,4,3,3,6,15,6] = [] ∧
    prefixPredecessors [7,8,9,13,13,7,2,14] = [[3,14,4,6,16,13,0,17],[3,14,9,6,6,13,10,16]] ∧
    prefixPredecessors [3,14,4,6,16,13,0,17] = [[1,17,1,13,7,16,9,18]] ∧
    prefixPredecessors [3,14,9,6,6,13,10,16] = [[1,17,4,3,3,6,15,7],[1,17,9,2,13,6,5,8]] := by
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
    prefixPredecessors [1,17,9,2,13,6,5,8] = [] ∧
    prefixPredecessors [7,8,14,13,3,7,12,14] = [[3,14,6,16,11,3,6,7]] ∧
    prefixPredecessors [3,14,6,16,11,3,6,7] = [[1,17,2,18,5,1,13,3]] ∧
    prefixPredecessors [14,17,9,7,16,6,5,9] = [[7,8,9,13,17,12,12,4],[7,8,9,13,17,12,12,9],[7,8,14,13,7,13,2,4]] ∧
    prefixPredecessors [7,8,9,13,17,12,12,4] = [[3,14,4,6,18,15,15,11],[3,14,9,6,8,16,5,12]] ∧
    prefixPredecessors [3,14,4,6,18,15,15,11] = [[1,17,1,13,8,17,17,5]] ∧
    prefixPredecessors [3,14,9,6,8,16,5,12] = [[1,17,4,3,4,8,2,16],[1,17,9,2,14,7,12,15]] ∧
    prefixPredecessors [7,8,9,13,17,12,12,9] = [[3,14,4,6,18,15,15,14],[3,14,9,6,8,16,5,9],[3,14,9,6,8,16,5,14]] ∧
    prefixPredecessors [3,14,4,6,18,15,15,14] = [[1,17,1,13,8,17,17,6]] ∧
    prefixPredecessors [1,17,1,13,8,17,17,6] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,5,9] = [[1,17,4,3,4,8,2,9],[1,17,4,3,4,8,2,14],[1,17,9,2,14,7,12,14]] ∧
    prefixPredecessors [1,17,4,3,4,8,2,9] = [] ∧
    prefixPredecessors [1,17,4,3,4,8,2,14] = [] ∧
    prefixPredecessors [1,17,9,2,14,7,12,14] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,5,14] = [[1,17,4,3,4,8,2,17],[1,17,9,2,14,7,12,16]] ∧
    prefixPredecessors [1,17,4,3,4,8,2,17] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,2,4] = [[3,14,6,16,13,6,1,2]] ∧
    prefixPredecessors [3,14,6,16,13,6,1,2] = [[1,17,2,18,6,3,0,11]] ∧
    prefixPredecessors [14,17,9,7,16,15,5,9] = [[7,8,9,13,17,17,2,4],[7,8,14,13,7,17,12,4],[7,8,14,13,7,17,12,9]] ∧
    prefixPredecessors [7,8,9,13,17,17,2,4] = [[3,14,4,6,18,18,0,12],[3,14,9,6,8,18,10,11]] ∧
    prefixPredecessors [3,14,4,6,18,18,0,12] = [] ∧
    prefixPredecessors [3,14,9,6,8,18,10,11] = [[1,17,4,3,4,9,5,5],[1,17,9,2,14,8,15,5]] ∧
    prefixPredecessors [1,17,9,2,14,8,15,5] = [] ∧
    prefixPredecessors [7,8,14,13,7,17,12,4] = [[3,14,6,16,13,8,6,2]] ∧
    prefixPredecessors [3,14,6,16,13,8,6,2] = [[1,17,2,18,6,4,3,1]] ∧
    prefixPredecessors [7,8,14,13,7,17,12,9] = [[3,14,6,16,13,8,6,4]] ∧
    prefixPredecessors [3,14,6,16,13,8,6,4] = [[1,17,2,18,6,4,3,2]] ∧
    prefixPredecessors [1,17,2,18,6,4,3,2] = [] ∧
    prefixPredecessors [11,6,16,15,10,8,13,2] = [[5,13,7,17,14,13,16,0]] ∧
    prefixPredecessors [5,13,7,17,14,13,16,0] = [[14,17,9,7,7,6,9,10],[14,17,9,7,16,6,9,10]] ∧
    prefixPredecessors [14,17,9,7,7,6,9,10] = [[7,8,9,13,13,2,9,15],[7,8,9,13,13,2,14,14],[7,8,14,13,3,3,4,15]] ∧
    prefixPredecessors [7,8,9,13,13,2,9,15] = [[3,14,4,6,16,10,14,7],[3,14,9,6,6,11,4,7],[3,14,9,6,6,11,9,7]] := by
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
    prefixPredecessors [3,14,4,6,16,10,14,7] = [[1,17,1,13,7,15,6,13]] ∧
    prefixPredecessors [1,17,1,13,7,15,6,13] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,4,7] = [[1,17,4,3,3,5,12,3],[1,17,9,2,13,5,2,3]] ∧
    prefixPredecessors [1,17,4,3,3,5,12,3] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,2,3] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,9,7] = [[1,17,4,3,3,5,9,13],[1,17,4,3,3,5,14,13],[1,17,9,2,13,5,4,13]] ∧
    prefixPredecessors [1,17,4,3,3,5,9,13] = [] ∧
    prefixPredecessors [1,17,4,3,3,5,14,13] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,4,13] = [] ∧
    prefixPredecessors [7,8,9,13,13,2,14,14] = [[3,14,4,6,16,10,16,16],[3,14,9,6,6,11,6,17]] ∧
    prefixPredecessors [3,14,4,6,16,10,16,16] = [[1,17,1,13,7,15,7,18]] ∧
    prefixPredecessors [1,17,1,13,7,15,7,18] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,6,17] = [[1,17,4,3,3,5,13,8],[1,17,9,2,13,5,3,8]] ∧
    prefixPredecessors [1,17,4,3,3,5,13,8] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,3,8] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,4,15] = [[3,14,6,16,11,1,2,7]] ∧
    prefixPredecessors [3,14,6,16,11,1,2,7] = [[1,17,2,18,5,0,11,3]] ∧
    prefixPredecessors [1,17,2,18,5,0,11,3] = [] ∧
    prefixPredecessors [14,17,9,7,16,6,9,10] = [[7,8,9,13,17,12,14,4],[7,8,14,13,7,13,4,5],[7,8,14,13,7,13,9,4]] ∧
    prefixPredecessors [7,8,9,13,17,12,14,4] = [[3,14,4,6,18,15,16,11],[3,14,9,6,8,16,6,12]] ∧
    prefixPredecessors [3,14,4,6,18,15,16,11] = [[1,17,1,13,8,17,17,15]] ∧
    prefixPredecessors [1,17,1,13,8,17,17,15] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,6,12] = [[1,17,4,3,4,8,3,6],[1,17,9,2,14,7,13,5]] ∧
    prefixPredecessors [1,17,4,3,4,8,3,6] = [] ∧
    prefixPredecessors [1,17,9,2,14,7,13,5] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,4,5] = [[3,14,6,16,13,6,2,2]] ∧
    prefixPredecessors [3,14,6,16,13,6,2,2] = [[1,17,2,18,6,3,1,1]] ∧
    prefixPredecessors [1,17,2,18,6,3,1,1] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,9,4] = [[3,14,6,16,13,6,4,12]] ∧
    prefixPredecessors [3,14,6,16,13,6,4,12] = [[1,17,2,18,6,3,2,6]] ∧
    prefixPredecessors [1,17,2,18,6,3,2,6] = [] ∧
    prefixPredecessors [11,6,16,15,10,8,13,11] = [[5,13,7,17,14,13,16,5]] := by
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
    prefixPredecessors [5,13,7,17,14,13,16,5] = [[2,16,13,8,7,6,18,2],[14,17,9,7,7,6,9,15],[14,17,9,7,16,6,9,15]] ∧
    prefixPredecessors [2,16,13,8,7,6,18,2] = [[1,8,6,14,3,3,9,1]] ∧
    prefixPredecessors [1,8,6,14,3,3,9,1] = [] ∧
    prefixPredecessors [14,17,9,7,7,6,9,15] = [[7,8,9,13,13,2,9,17],[7,8,9,13,13,2,14,17],[7,8,14,13,3,3,4,17]] ∧
    prefixPredecessors [7,8,9,13,13,2,9,17] = [[3,14,4,6,16,10,14,8],[3,14,9,6,6,11,4,8],[3,14,9,6,6,11,9,8]] ∧
    prefixPredecessors [3,14,4,6,16,10,14,8] = [[1,17,1,13,7,15,6,14]] ∧
    prefixPredecessors [1,17,1,13,7,15,6,14] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,4,8] = [[1,17,4,3,3,5,12,3],[1,17,9,2,13,5,2,4]] ∧
    prefixPredecessors [1,17,9,2,13,5,2,4] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,9,8] = [[1,17,4,3,3,5,9,14],[1,17,4,3,3,5,14,13],[1,17,9,2,13,5,4,14]] ∧
    prefixPredecessors [1,17,4,3,3,5,9,14] = [] ∧
    prefixPredecessors [1,17,9,2,13,5,4,14] = [] ∧
    prefixPredecessors [7,8,9,13,13,2,14,17] = [[3,14,4,6,16,10,16,18],[3,14,9,6,6,11,6,18]] ∧
    prefixPredecessors [3,14,4,6,16,10,16,18] = [] ∧
    prefixPredecessors [3,14,9,6,6,11,6,18] = [[1,17,4,3,3,5,13,8],[1,17,9,2,13,5,3,9]] ∧
    prefixPredecessors [1,17,9,2,13,5,3,9] = [] ∧
    prefixPredecessors [7,8,14,13,3,3,4,17] = [[3,14,6,16,11,1,2,8]] ∧
    prefixPredecessors [3,14,6,16,11,1,2,8] = [[1,17,2,18,5,0,11,3]] ∧
    prefixPredecessors [14,17,9,7,16,6,9,15] = [[7,8,9,13,17,12,14,7],[7,8,14,13,7,13,4,7],[7,8,14,13,7,13,9,7]] ∧
    prefixPredecessors [7,8,9,13,17,12,14,7] = [[3,14,4,6,18,15,16,13],[3,14,9,6,8,16,6,13]] ∧
    prefixPredecessors [3,14,4,6,18,15,16,13] = [[1,17,1,13,8,17,17,16]] ∧
    prefixPredecessors [1,17,1,13,8,17,17,16] = [] ∧
    prefixPredecessors [3,14,9,6,8,16,6,13] = [[1,17,4,3,4,8,3,6],[1,17,9,2,14,7,13,6]] ∧
    prefixPredecessors [1,17,9,2,14,7,13,6] = [] ∧
    prefixPredecessors [7,8,14,13,7,13,4,7] = [[3,14,6,16,13,6,2,3]] ∧
    prefixPredecessors [3,14,6,16,13,6,2,3] = [[1,17,2,18,6,3,1,1]] ∧
    prefixPredecessors [7,8,14,13,7,13,9,7] = [[3,14,6,16,13,6,4,13]] ∧
    prefixPredecessors [3,14,6,16,13,6,4,13] = [[1,17,2,18,6,3,2,6]] ∧
    prefixPredecessors [11,6,16,15,10,17,4,2] = [[5,13,7,17,14,18,1,11]] ∧
    prefixPredecessors [5,13,7,17,14,18,1,11] = [[2,16,13,8,7,9,0,15]] ∧
    prefixPredecessors [2,16,13,8,7,9,0,15] = [[1,8,6,14,3,4,10,7]] ∧
    prefixPredecessors [1,8,6,14,3,4,10,7] = [] := by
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
    prefixPredecessors [11,6,16,15,10,17,4,11] = [[5,13,7,17,14,18,1,15]] ∧
    prefixPredecessors [5,13,7,17,14,18,1,15] = [[2,16,13,8,7,9,0,17]] ∧
    prefixPredecessors [2,16,13,8,7,9,0,17] = [[1,8,6,14,3,4,10,8]] ∧
    prefixPredecessors [1,8,6,14,3,4,10,8] = [] ∧
    prefixPredecessors [11,6,16,15,10,17,13,2] = [[5,13,7,17,14,18,6,1]] ∧
    prefixPredecessors [5,13,7,17,14,18,6,1] = [[2,16,13,8,7,9,3,0]] ∧
    prefixPredecessors [2,16,13,8,7,9,3,0] = [[1,8,6,14,3,4,11,9]] ∧
    prefixPredecessors [1,8,6,14,3,4,11,9] = [] ∧
    prefixPredecessors [11,6,16,15,10,17,13,11] = [[5,13,7,17,14,18,6,5]] ∧
    prefixPredecessors [5,13,7,17,14,18,6,5] = [[2,16,13,8,7,9,3,2]] ∧
    prefixPredecessors [2,16,13,8,7,9,3,2] = [[1,8,6,14,3,4,11,10]] ∧
    prefixPredecessors [1,8,6,14,3,4,11,10] = [] ∧
    prefixPredecessors [11,15,7,6,1,8,4,2] = [[5,17,13,2,10,13,11,10]] ∧
    prefixPredecessors [5,17,13,2,10,13,11,10] = [[2,18,16,0,15,6,5,15]] ∧
    prefixPredecessors [2,18,16,0,15,6,5,15] = [[1,9,8,0,7,13,2,7]] ∧
    prefixPredecessors [1,9,8,0,7,13,2,7] = [] ∧
    prefixPredecessors [11,15,7,6,1,8,4,11] = [[5,17,13,2,10,13,11,15]] ∧
    prefixPredecessors [5,17,13,2,10,13,11,15] = [[2,18,16,0,15,6,5,17]] ∧
    prefixPredecessors [2,18,16,0,15,6,5,17] = [[1,9,8,0,7,13,2,8]] ∧
    prefixPredecessors [1,9,8,0,7,13,2,8] = [] ∧
    prefixPredecessors [11,15,7,6,1,8,13,2] = [[5,17,13,2,10,13,16,0]] ∧
    prefixPredecessors [5,17,13,2,10,13,16,0] = [[2,18,16,0,15,6,8,0]] := by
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
    by decide +kernel⟩

#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows08.rows_11

end Actual196CommonHeadEighteenThirdSavedRows08
