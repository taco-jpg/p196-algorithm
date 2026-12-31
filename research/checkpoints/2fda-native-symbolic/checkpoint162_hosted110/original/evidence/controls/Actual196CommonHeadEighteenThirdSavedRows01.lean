import P196.Agent104P620Witness.PrefixInverse

/-!
Exact remaining saved rows of the local third-head18-root exploration.
These are row-equality certificates only. Open frontiers remain open.
The1058 rows used by the separate32-prefix rank certificate are omitted.
The data below comes from saved exploration; no inverse generator is rerun.
-/
namespace Actual196CommonHeadEighteenThirdSavedRows01

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [10,17,9,4,9,17,16,16] = [[5,8,9,12,4,8,18,7],[5,8,9,12,9,8,8,8],[5,8,14,11,14,8,8,8]] ∧
    prefixPredecessors [5,8,9,12,4,8,18,7] = [[2,14,4,6,2,4,9,3]] ∧
    prefixPredecessors [2,14,4,6,2,4,9,3] = [[1,7,2,3,1,2,4,11]] ∧
    prefixPredecessors [5,8,9,12,9,8,8,8] = [[2,14,4,6,4,14,3,14],[2,14,9,5,9,14,3,14],[2,14,9,5,14,13,13,13],[14,3,6,6,3,5,3,5],[14,3,6,6,3,5,3,14],[14,3,6,6,3,5,12,5],[14,3,6,6,3,5,12,14],[14,3,6,6,3,14,3,5],[14,3,6,6,3,14,3,14],[14,3,6,6,3,14,12,5],[14,3,6,6,3,14,12,14],[14,3,6,6,12,5,3,5],[14,3,6,6,12,5,3,14],[14,3,6,6,12,5,12,5],[14,3,6,6,12,5,12,14],[14,3,6,6,12,14,3,5],[14,3,6,6,12,14,3,14],[14,3,6,6,12,14,12,5],[14,3,6,6,12,14,12,14],[14,3,6,15,3,5,3,5],[14,3,6,15,3,5,3,14],[14,3,6,15,3,5,12,5],[14,3,6,15,3,5,12,14],[14,3,6,15,3,14,3,5],[14,3,6,15,3,14,3,14],[14,3,6,15,3,14,12,5],[14,3,6,15,3,14,12,14],[14,3,6,15,12,5,3,5],[14,3,6,15,12,5,3,14],[14,3,6,15,12,5,12,5],[14,3,6,15,12,5,12,14],[14,3,6,15,12,14,3,5],[14,3,6,15,12,14,3,14],[14,3,6,15,12,14,12,5],[14,3,6,15,12,14,12,14],[14,3,15,6,3,5,3,5],[14,3,15,6,3,5,3,14],[14,3,15,6,3,5,12,5],[14,3,15,6,3,5,12,14],[14,3,15,6,3,14,3,5],[14,3,15,6,3,14,3,14],[14,3,15,6,3,14,12,5],[14,3,15,6,3,14,12,14],[14,3,15,6,12,5,3,5],[14,3,15,6,12,5,3,14],[14,3,15,6,12,5,12,5],[14,3,15,6,12,5,12,14],[14,3,15,6,12,14,3,5],[14,3,15,6,12,14,3,14],[14,3,15,6,12,14,12,5],[14,3,15,6,12,14,12,14],[14,3,15,15,3,5,3,5],[14,3,15,15,3,5,3,14],[14,3,15,15,3,5,12,5],[14,3,15,15,3,5,12,14],[14,3,15,15,3,14,3,5],[14,3,15,15,3,14,3,14],[14,3,15,15,3,14,12,5],[14,3,15,15,3,14,12,14],[14,3,15,15,12,5,3,5],[14,3,15,15,12,5,3,14],[14,3,15,15,12,5,12,5],[14,3,15,15,12,5,12,14],[14,3,15,15,12,14,3,5],[14,3,15,15,12,14,3,14],[14,3,15,15,12,14,12,5],[14,3,15,15,12,14,12,14],[14,12,6,6,3,5,3,5],[14,12,6,6,3,5,3,14],[14,12,6,6,3,5,12,5],[14,12,6,6,3,5,12,14],[14,12,6,6,3,14,3,5],[14,12,6,6,3,14,3,14],[14,12,6,6,3,14,12,5],[14,12,6,6,3,14,12,14],[14,12,6,6,12,5,3,5],[14,12,6,6,12,5,3,14],[14,12,6,6,12,5,12,5],[14,12,6,6,12,5,12,14],[14,12,6,6,12,14,3,5],[14,12,6,6,12,14,3,14],[14,12,6,6,12,14,12,5],[14,12,6,6,12,14,12,14],[14,12,6,15,3,5,3,5],[14,12,6,15,3,5,3,14],[14,12,6,15,3,5,12,5],[14,12,6,15,3,5,12,14],[14,12,6,15,3,14,3,5],[14,12,6,15,3,14,3,14],[14,12,6,15,3,14,12,5],[14,12,6,15,3,14,12,14],[14,12,6,15,12,5,3,5],[14,12,6,15,12,5,3,14],[14,12,6,15,12,5,12,5],[14,12,6,15,12,5,12,14],[14,12,6,15,12,14,3,5],[14,12,6,15,12,14,3,14],[14,12,6,15,12,14,12,5],[14,12,6,15,12,14,12,14],[14,12,15,6,3,5,3,5],[14,12,15,6,3,5,3,14],[14,12,15,6,3,5,12,5],[14,12,15,6,3,5,12,14],[14,12,15,6,3,14,3,5],[14,12,15,6,3,14,3,14],[14,12,15,6,3,14,12,5],[14,12,15,6,3,14,12,14],[14,12,15,6,12,5,3,5],[14,12,15,6,12,5,3,14],[14,12,15,6,12,5,12,5],[14,12,15,6,12,5,12,14],[14,12,15,6,12,14,3,5],[14,12,15,6,12,14,3,14],[14,12,15,6,12,14,12,5],[14,12,15,6,12,14,12,14],[14,12,15,15,3,5,3,5],[14,12,15,15,3,5,3,14],[14,12,15,15,3,5,12,5],[14,12,15,15,3,5,12,14],[14,12,15,15,3,14,3,5],[14,12,15,15,3,14,3,14],[14,12,15,15,3,14,12,5],[14,12,15,15,3,14,12,14],[14,12,15,15,12,5,3,5],[14,12,15,15,12,5,3,14],[14,12,15,15,12,5,12,5],[14,12,15,15,12,5,12,14],[14,12,15,15,12,14,3,5],[14,12,15,15,12,14,3,14],[14,12,15,15,12,14,12,5],[14,12,15,15,12,14,12,14]] ∧
    prefixPredecessors [2,14,4,6,4,14,3,14] = [[1,7,2,3,2,7,1,17]] ∧
    prefixPredecessors [2,14,9,5,9,14,3,14] = [[1,7,4,12,14,6,11,16]] ∧
    prefixPredecessors [2,14,9,5,14,13,13,13] = [[1,7,4,12,16,16,6,6]] ∧
    prefixPredecessors [14,3,6,6,3,5,3,5] = [[7,1,13,2,11,12,1,2]] ∧
    prefixPredecessors [14,3,6,6,3,5,3,14] = [[7,1,13,2,11,12,1,7]] ∧
    prefixPredecessors [14,3,6,6,3,5,12,5] = [[7,1,13,2,11,12,5,12]] ∧
    prefixPredecessors [14,3,6,6,3,5,12,14] = [[7,1,13,2,11,12,5,17]] ∧
    prefixPredecessors [14,3,6,6,3,14,3,5] = [[7,1,13,2,11,16,11,2]] ∧
    prefixPredecessors [14,3,6,6,3,14,3,14] = [[7,1,13,2,11,16,11,6]] ∧
    prefixPredecessors [14,3,6,6,3,14,12,5] = [[7,1,13,2,11,16,15,12]] ∧
    prefixPredecessors [14,3,6,6,3,14,12,14] = [[7,1,13,2,11,16,15,16]] ∧
    prefixPredecessors [14,3,6,6,12,5,3,5] = [[7,1,13,2,16,2,1,12]] ∧
    prefixPredecessors [14,3,6,6,12,5,3,14] = [[7,1,13,2,16,2,1,17]] ∧
    prefixPredecessors [14,3,6,6,12,5,12,5] = [[7,1,13,2,16,2,6,2]] ∧
    prefixPredecessors [14,3,6,6,12,5,12,14] = [[7,1,13,2,16,2,6,7]] ∧
    prefixPredecessors [14,3,6,6,12,14,3,5] = [[7,1,13,2,16,6,11,12]] ∧
    prefixPredecessors [14,3,6,6,12,14,3,14] = [[7,1,13,2,16,6,11,16]] ∧
    prefixPredecessors [14,3,6,6,12,14,12,5] = [[7,1,13,2,16,6,16,2]] ∧
    prefixPredecessors [14,3,6,6,12,14,12,14] = [[7,1,13,2,16,6,16,6]] ∧
    prefixPredecessors [14,3,6,15,3,5,3,5] = [[7,1,13,7,1,12,11,2]] ∧
    prefixPredecessors [14,3,6,15,3,5,3,14] = [[7,1,13,7,1,12,11,6]] ∧
    prefixPredecessors [14,3,6,15,3,5,12,5] = [[7,1,13,7,1,12,15,12]] ∧
    prefixPredecessors [14,3,6,15,3,5,12,14] = [[7,1,13,7,1,12,15,16]] ∧
    prefixPredecessors [14,3,6,15,3,14,3,5] = [[7,1,13,7,1,17,1,2]] ∧
    prefixPredecessors [14,3,6,15,3,14,3,14] = [[7,1,13,7,1,17,1,7]] ∧
    prefixPredecessors [14,3,6,15,3,14,12,5] = [[7,1,13,7,1,17,5,12]] ∧
    prefixPredecessors [14,3,6,15,3,14,12,14] = [[7,1,13,7,1,17,5,17]] ∧
    prefixPredecessors [14,3,6,15,12,5,3,5] = [[7,1,13,7,6,2,11,12]] := by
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
    prefixPredecessors [14,3,6,15,12,5,3,14] = [[7,1,13,7,6,2,11,16]] ∧
    prefixPredecessors [14,3,6,15,12,5,12,5] = [[7,1,13,7,6,2,16,2]] ∧
    prefixPredecessors [14,3,6,15,12,5,12,14] = [[7,1,13,7,6,2,16,6]] ∧
    prefixPredecessors [14,3,6,15,12,14,3,5] = [[7,1,13,7,6,7,1,12]] ∧
    prefixPredecessors [14,3,6,15,12,14,3,14] = [[7,1,13,7,6,7,1,17]] ∧
    prefixPredecessors [14,3,6,15,12,14,12,5] = [[7,1,13,7,6,7,6,2]] ∧
    prefixPredecessors [14,3,6,15,12,14,12,14] = [[7,1,13,7,6,7,6,7]] ∧
    prefixPredecessors [14,3,15,6,3,5,3,5] = [[7,1,17,12,11,2,1,12]] ∧
    prefixPredecessors [14,3,15,6,3,5,3,14] = [[7,1,17,12,11,2,1,17]] ∧
    prefixPredecessors [14,3,15,6,3,5,12,5] = [[7,1,17,12,11,2,6,2]] ∧
    prefixPredecessors [14,3,15,6,3,5,12,14] = [[7,1,17,12,11,2,6,7]] ∧
    prefixPredecessors [14,3,15,6,3,14,3,5] = [[7,1,17,12,11,6,11,12]] ∧
    prefixPredecessors [14,3,15,6,3,14,3,14] = [[7,1,17,12,11,6,11,16]] ∧
    prefixPredecessors [14,3,15,6,3,14,12,5] = [[7,1,17,12,11,6,16,2]] ∧
    prefixPredecessors [14,3,15,6,3,14,12,14] = [[7,1,17,12,11,6,16,6]] ∧
    prefixPredecessors [14,3,15,6,12,5,3,5] = [[7,1,17,12,15,12,1,2]] ∧
    prefixPredecessors [14,3,15,6,12,5,3,14] = [[7,1,17,12,15,12,1,7]] ∧
    prefixPredecessors [14,3,15,6,12,5,12,5] = [[7,1,17,12,15,12,5,12]] ∧
    prefixPredecessors [14,3,15,6,12,5,12,14] = [[7,1,17,12,15,12,5,17]] ∧
    prefixPredecessors [14,3,15,6,12,14,3,5] = [[7,1,17,12,15,16,11,2]] ∧
    prefixPredecessors [14,3,15,6,12,14,3,14] = [[7,1,17,12,15,16,11,6]] ∧
    prefixPredecessors [14,3,15,6,12,14,12,5] = [[7,1,17,12,15,16,15,12]] ∧
    prefixPredecessors [14,3,15,6,12,14,12,14] = [[7,1,17,12,15,16,15,16]] ∧
    prefixPredecessors [14,3,15,15,3,5,3,5] = [[7,1,17,17,1,2,11,12]] ∧
    prefixPredecessors [14,3,15,15,3,5,3,14] = [[7,1,17,17,1,2,11,16]] ∧
    prefixPredecessors [14,3,15,15,3,5,12,5] = [[7,1,17,17,1,2,16,2]] ∧
    prefixPredecessors [14,3,15,15,3,5,12,14] = [[7,1,17,17,1,2,16,6]] ∧
    prefixPredecessors [14,3,15,15,3,14,3,5] = [[7,1,17,17,1,7,1,12]] ∧
    prefixPredecessors [14,3,15,15,3,14,3,14] = [[7,1,17,17,1,7,1,17]] ∧
    prefixPredecessors [14,3,15,15,3,14,12,5] = [[7,1,17,17,1,7,6,2]] ∧
    prefixPredecessors [14,3,15,15,3,14,12,14] = [[7,1,17,17,1,7,6,7]] ∧
    prefixPredecessors [14,3,15,15,12,5,3,5] = [[7,1,17,17,5,12,11,2]] := by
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
    prefixPredecessors [14,3,15,15,12,5,3,14] = [[7,1,17,17,5,12,11,6]] ∧
    prefixPredecessors [14,3,15,15,12,5,12,5] = [[7,1,17,17,5,12,15,12]] ∧
    prefixPredecessors [14,3,15,15,12,5,12,14] = [[7,1,17,17,5,12,15,16]] ∧
    prefixPredecessors [14,3,15,15,12,14,3,5] = [[7,1,17,17,5,17,1,2]] ∧
    prefixPredecessors [14,3,15,15,12,14,3,14] = [[7,1,17,17,5,17,1,7]] ∧
    prefixPredecessors [14,3,15,15,12,14,12,5] = [[7,1,17,17,5,17,5,12]] ∧
    prefixPredecessors [14,3,15,15,12,14,12,14] = [[7,1,17,17,5,17,5,17]] ∧
    prefixPredecessors [14,12,6,6,3,5,3,5] = [[7,6,3,3,1,12,11,2]] ∧
    prefixPredecessors [14,12,6,6,3,5,3,14] = [[7,6,3,3,1,12,11,6]] ∧
    prefixPredecessors [14,12,6,6,3,5,12,5] = [[7,6,3,3,1,12,15,12]] ∧
    prefixPredecessors [14,12,6,6,3,5,12,14] = [[7,6,3,3,1,12,15,16]] ∧
    prefixPredecessors [14,12,6,6,3,14,3,5] = [[7,6,3,3,1,17,1,2]] ∧
    prefixPredecessors [14,12,6,6,3,14,3,14] = [[7,6,3,3,1,17,1,7]] ∧
    prefixPredecessors [14,12,6,6,3,14,12,5] = [[7,6,3,3,1,17,5,12]] ∧
    prefixPredecessors [14,12,6,6,3,14,12,14] = [[7,6,3,3,1,17,5,17]] ∧
    prefixPredecessors [14,12,6,6,12,5,3,5] = [[7,6,3,3,6,2,11,12]] ∧
    prefixPredecessors [14,12,6,6,12,5,3,14] = [[7,6,3,3,6,2,11,16]] ∧
    prefixPredecessors [14,12,6,6,12,5,12,5] = [[7,6,3,3,6,2,16,2]] ∧
    prefixPredecessors [14,12,6,6,12,5,12,14] = [[7,6,3,3,6,2,16,6]] ∧
    prefixPredecessors [14,12,6,6,12,14,3,5] = [[7,6,3,3,6,7,1,12]] ∧
    prefixPredecessors [14,12,6,6,12,14,3,14] = [[7,6,3,3,6,7,1,17]] ∧
    prefixPredecessors [14,12,6,6,12,14,12,5] = [[7,6,3,3,6,7,6,2]] ∧
    prefixPredecessors [14,12,6,6,12,14,12,14] = [[7,6,3,3,6,7,6,7]] ∧
    prefixPredecessors [14,12,6,15,3,5,3,5] = [[7,6,3,7,11,12,1,2]] ∧
    prefixPredecessors [14,12,6,15,3,5,3,14] = [[7,6,3,7,11,12,1,7]] ∧
    prefixPredecessors [14,12,6,15,3,5,12,5] = [[7,6,3,7,11,12,5,12]] ∧
    prefixPredecessors [14,12,6,15,3,5,12,14] = [[7,6,3,7,11,12,5,17]] ∧
    prefixPredecessors [14,12,6,15,3,14,3,5] = [[7,6,3,7,11,16,11,2]] ∧
    prefixPredecessors [14,12,6,15,3,14,3,14] = [[7,6,3,7,11,16,11,6]] ∧
    prefixPredecessors [14,12,6,15,3,14,12,5] = [[7,6,3,7,11,16,15,12]] ∧
    prefixPredecessors [14,12,6,15,3,14,12,14] = [[7,6,3,7,11,16,15,16]] ∧
    prefixPredecessors [14,12,6,15,12,5,3,5] = [[7,6,3,7,16,2,1,12]] := by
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
    prefixPredecessors [14,12,6,15,12,5,3,14] = [[7,6,3,7,16,2,1,17]] ∧
    prefixPredecessors [14,12,6,15,12,5,12,5] = [[7,6,3,7,16,2,6,2]] ∧
    prefixPredecessors [14,12,6,15,12,5,12,14] = [[7,6,3,7,16,2,6,7]] ∧
    prefixPredecessors [14,12,6,15,12,14,3,5] = [[7,6,3,7,16,6,11,12]] ∧
    prefixPredecessors [14,12,6,15,12,14,3,14] = [[7,6,3,7,16,6,11,16]] ∧
    prefixPredecessors [14,12,6,15,12,14,12,5] = [[7,6,3,7,16,6,16,2]] ∧
    prefixPredecessors [14,12,6,15,12,14,12,14] = [[7,6,3,7,16,6,16,6]] ∧
    prefixPredecessors [14,12,15,6,3,5,3,5] = [[7,6,7,13,1,2,11,12]] ∧
    prefixPredecessors [14,12,15,6,3,5,3,14] = [[7,6,7,13,1,2,11,16]] ∧
    prefixPredecessors [14,12,15,6,3,5,12,5] = [[7,6,7,13,1,2,16,2]] ∧
    prefixPredecessors [14,12,15,6,3,5,12,14] = [[7,6,7,13,1,2,16,6]] ∧
    prefixPredecessors [14,12,15,6,3,14,3,5] = [[7,6,7,13,1,7,1,12]] ∧
    prefixPredecessors [14,12,15,6,3,14,3,14] = [[7,6,7,13,1,7,1,17]] ∧
    prefixPredecessors [14,12,15,6,3,14,12,5] = [[7,6,7,13,1,7,6,2]] ∧
    prefixPredecessors [14,12,15,6,3,14,12,14] = [[7,6,7,13,1,7,6,7]] ∧
    prefixPredecessors [14,12,15,6,12,5,3,5] = [[7,6,7,13,5,12,11,2]] ∧
    prefixPredecessors [14,12,15,6,12,5,3,14] = [[7,6,7,13,5,12,11,6]] ∧
    prefixPredecessors [14,12,15,6,12,5,12,5] = [[7,6,7,13,5,12,15,12]] ∧
    prefixPredecessors [14,12,15,6,12,5,12,14] = [[7,6,7,13,5,12,15,16]] ∧
    prefixPredecessors [14,12,15,6,12,14,3,5] = [[7,6,7,13,5,17,1,2]] ∧
    prefixPredecessors [14,12,15,6,12,14,3,14] = [[7,6,7,13,5,17,1,7]] ∧
    prefixPredecessors [14,12,15,6,12,14,12,5] = [[7,6,7,13,5,17,5,12]] ∧
    prefixPredecessors [14,12,15,6,12,14,12,14] = [[7,6,7,13,5,17,5,17]] ∧
    prefixPredecessors [14,12,15,15,3,5,3,5] = [[7,6,7,17,11,2,1,12]] ∧
    prefixPredecessors [14,12,15,15,3,5,3,14] = [[7,6,7,17,11,2,1,17]] ∧
    prefixPredecessors [14,12,15,15,3,5,12,5] = [[7,6,7,17,11,2,6,2]] ∧
    prefixPredecessors [14,12,15,15,3,5,12,14] = [[7,6,7,17,11,2,6,7]] ∧
    prefixPredecessors [14,12,15,15,3,14,3,5] = [[7,6,7,17,11,6,11,12]] ∧
    prefixPredecessors [14,12,15,15,3,14,3,14] = [[7,6,7,17,11,6,11,16]] ∧
    prefixPredecessors [14,12,15,15,3,14,12,5] = [[7,6,7,17,11,6,16,2]] ∧
    prefixPredecessors [14,12,15,15,3,14,12,14] = [[7,6,7,17,11,6,16,6]] ∧
    prefixPredecessors [14,12,15,15,12,5,3,5] = [[7,6,7,17,15,12,1,2]] := by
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
    prefixPredecessors [14,12,15,15,12,5,3,14] = [[7,6,7,17,15,12,1,7]] ∧
    prefixPredecessors [14,12,15,15,12,5,12,5] = [[7,6,7,17,15,12,5,12]] ∧
    prefixPredecessors [14,12,15,15,12,5,12,14] = [[7,6,7,17,15,12,5,17]] ∧
    prefixPredecessors [14,12,15,15,12,14,3,5] = [[7,6,7,17,15,16,11,2]] ∧
    prefixPredecessors [14,12,15,15,12,14,3,14] = [[7,6,7,17,15,16,11,6]] ∧
    prefixPredecessors [14,12,15,15,12,14,12,5] = [[7,6,7,17,15,16,15,12]] ∧
    prefixPredecessors [14,12,15,15,12,14,12,14] = [[7,6,7,17,15,16,15,16]] ∧
    prefixPredecessors [5,8,14,11,14,8,8,8] = [[2,14,6,15,16,13,13,13]] ∧
    prefixPredecessors [2,14,6,15,16,13,13,13] = [[1,7,3,7,18,6,6,16]] ∧
    prefixPredecessors [5,17,12,0,0,14,9,0] = [] ∧
    prefixPredecessors [11,15,5,1,1,8,18,2] = [[5,17,12,0,0,14,8,11]] ∧
    prefixPredecessors [5,17,12,0,0,14,8,11] = [[2,18,15,9,9,16,13,15]] ∧
    prefixPredecessors [2,18,15,9,9,16,13,15] = [[1,9,7,9,9,18,6,7],[1,9,7,9,14,17,16,7],[1,9,7,14,14,7,16,17]] ∧
    prefixPredecessors [1,9,7,9,9,18,6,7] = [] ∧
    prefixPredecessors [1,9,7,9,14,17,16,7] = [] ∧
    prefixPredecessors [1,9,7,14,14,7,16,17] = [[10,17,9,4,9,17,8,9],[10,17,9,4,9,17,8,18],[10,17,9,4,9,17,17,18]] ∧
    prefixPredecessors [10,17,9,4,9,17,8,9] = [[5,8,9,12,4,8,14,4],[5,8,9,12,4,8,14,9],[5,8,9,12,9,8,4,4],[5,8,14,11,14,8,4,4]] ∧
    prefixPredecessors [5,8,9,12,4,8,14,4] = [[2,14,4,6,2,4,7,2],[2,14,9,5,12,3,17,1]] ∧
    prefixPredecessors [2,14,4,6,2,4,7,2] = [[1,7,2,3,1,2,3,11]] ∧
    prefixPredecessors [2,14,9,5,12,3,17,1] = [[1,7,4,12,15,11,8,0]] ∧
    prefixPredecessors [5,8,9,12,4,8,14,9] = [[2,14,4,6,2,4,7,4],[2,14,9,5,12,3,17,4],[2,14,9,5,12,3,17,9]] ∧
    prefixPredecessors [2,14,4,6,2,4,7,4] = [[1,7,2,3,1,2,3,12]] ∧
    prefixPredecessors [2,14,9,5,12,3,17,4] = [[1,7,4,12,15,11,8,2]] ∧
    prefixPredecessors [2,14,9,5,12,3,17,9] = [[1,7,4,12,15,11,8,4]] ∧
    prefixPredecessors [5,8,9,12,9,8,4,4] = [[2,14,4,6,4,14,1,12],[2,14,9,5,9,14,1,12],[2,14,9,5,14,13,11,11]] ∧
    prefixPredecessors [2,14,4,6,4,14,1,12] = [[1,7,2,3,2,7,0,16]] ∧
    prefixPredecessors [2,14,9,5,9,14,1,12] = [[1,7,4,12,14,6,10,15]] ∧
    prefixPredecessors [2,14,9,5,14,13,11,11] = [[1,7,4,12,16,16,5,5]] ∧
    prefixPredecessors [5,8,14,11,14,8,4,4] = [[2,14,6,15,16,13,11,11]] ∧
    prefixPredecessors [2,14,6,15,16,13,11,11] = [[1,7,3,7,18,6,5,15]] ∧
    prefixPredecessors [10,17,9,4,9,17,8,18] = [[5,8,9,12,4,8,14,8],[5,8,9,12,9,8,4,9],[5,8,14,11,14,8,4,9]] ∧
    prefixPredecessors [5,8,9,12,4,8,14,8] = [[2,14,4,6,2,4,7,4],[2,14,9,5,12,3,17,3]] := by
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
    prefixPredecessors [2,14,9,5,12,3,17,3] = [[1,7,4,12,15,11,8,1]] ∧
    prefixPredecessors [5,8,9,12,9,8,4,9] = [[2,14,4,6,4,14,1,9],[2,14,4,6,4,14,1,14],[2,14,9,5,9,14,1,9],[2,14,9,5,9,14,1,14],[2,14,9,5,14,13,11,14],[14,3,6,6,3,14,9,9],[14,3,6,6,12,14,9,9],[14,3,6,15,3,14,9,9],[14,3,6,15,12,14,9,9],[14,3,15,6,3,14,9,9],[14,3,15,6,12,14,9,9],[14,3,15,15,3,14,9,9],[14,3,15,15,12,14,9,9],[14,12,6,6,3,14,9,9],[14,12,6,6,12,14,9,9],[14,12,6,15,3,14,9,9],[14,12,6,15,12,14,9,9],[14,12,15,6,3,14,9,9],[14,12,15,6,12,14,9,9],[14,12,15,15,3,14,9,9],[14,12,15,15,12,14,9,9]] ∧
    prefixPredecessors [2,14,4,6,4,14,1,14] = [[1,7,2,3,2,7,0,17]] ∧
    prefixPredecessors [2,14,9,5,9,14,1,14] = [[1,7,4,12,14,6,10,16]] ∧
    prefixPredecessors [2,14,9,5,14,13,11,14] = [[1,7,4,12,16,16,5,7]] ∧
    prefixPredecessors [14,3,6,6,3,14,9,9] = [[7,1,13,2,11,16,14,4],[7,1,13,2,11,16,14,9]] ∧
    prefixPredecessors [14,3,6,6,12,14,9,9] = [[7,1,13,2,16,6,9,9],[7,1,13,2,16,6,9,14],[7,1,13,2,16,6,14,14]] ∧
    prefixPredecessors [14,3,6,15,3,14,9,9] = [[7,1,13,7,1,17,4,4],[7,1,13,7,1,17,9,4],[7,1,13,7,1,17,9,9]] ∧
    prefixPredecessors [14,3,6,15,12,14,9,9] = [[7,1,13,7,6,7,4,9],[7,1,13,7,6,7,4,14]] ∧
    prefixPredecessors [14,3,15,6,3,14,9,9] = [[7,1,17,12,11,6,9,9],[7,1,17,12,11,6,9,14],[7,1,17,12,11,6,14,14]] ∧
    prefixPredecessors [14,3,15,6,12,14,9,9] = [[7,1,17,12,15,16,14,4],[7,1,17,12,15,16,14,9]] ∧
    prefixPredecessors [14,3,15,15,3,14,9,9] = [[7,1,17,17,1,7,4,9],[7,1,17,17,1,7,4,14]] ∧
    prefixPredecessors [14,3,15,15,12,14,9,9] = [[7,1,17,17,5,17,4,4],[7,1,17,17,5,17,9,4],[7,1,17,17,5,17,9,9]] ∧
    prefixPredecessors [14,12,6,6,3,14,9,9] = [[7,6,3,3,1,17,4,4],[7,6,3,3,1,17,9,4],[7,6,3,3,1,17,9,9]] ∧
    prefixPredecessors [14,12,6,6,12,14,9,9] = [[7,6,3,3,6,7,4,9],[7,6,3,3,6,7,4,14]] ∧
    prefixPredecessors [14,12,6,15,3,14,9,9] = [[7,6,3,7,11,16,14,4],[7,6,3,7,11,16,14,9]] ∧
    prefixPredecessors [14,12,6,15,12,14,9,9] = [[7,6,3,7,16,6,9,9],[7,6,3,7,16,6,9,14],[7,6,3,7,16,6,14,14]] ∧
    prefixPredecessors [14,12,15,6,3,14,9,9] = [[7,6,7,13,1,7,4,9],[7,6,7,13,1,7,4,14]] ∧
    prefixPredecessors [14,12,15,6,12,14,9,9] = [[7,6,7,13,5,17,4,4],[7,6,7,13,5,17,9,4],[7,6,7,13,5,17,9,9]] ∧
    prefixPredecessors [14,12,15,15,3,14,9,9] = [[7,6,7,17,11,6,9,9],[7,6,7,17,11,6,9,14],[7,6,7,17,11,6,14,14]] ∧
    prefixPredecessors [14,12,15,15,12,14,9,9] = [[7,6,7,17,15,16,14,4],[7,6,7,17,15,16,14,9]] ∧
    prefixPredecessors [5,8,14,11,14,8,4,9] = [[2,14,6,15,16,13,11,14]] ∧
    prefixPredecessors [2,14,6,15,16,13,11,14] = [[1,7,3,7,18,6,5,17]] ∧
    prefixPredecessors [10,17,9,4,9,17,17,18] = [[5,8,9,12,4,8,18,18]] ∧
    prefixPredecessors [5,8,9,12,4,8,18,18] = [[2,14,4,6,2,4,9,9]] ∧
    prefixPredecessors [2,14,4,6,2,4,9,9] = [[1,7,2,3,1,2,4,9],[1,7,2,3,1,2,4,14]] ∧
    prefixPredecessors [11,15,5,1,1,8,18,11] = [[5,17,12,0,0,14,8,15]] ∧
    prefixPredecessors [5,17,12,0,0,14,8,15] = [[2,18,15,9,9,16,13,17]] ∧
    prefixPredecessors [2,18,15,9,9,16,13,17] = [[1,9,7,9,9,18,6,8],[1,9,7,9,14,17,16,8],[1,9,7,14,14,7,16,18]] ∧
    prefixPredecessors [1,9,7,9,9,18,6,8] = [] ∧
    prefixPredecessors [1,9,7,9,14,17,16,8] = [] ∧
    prefixPredecessors [1,9,7,14,14,7,16,18] = [[10,17,9,4,9,17,8,9]] := by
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
    prefixPredecessors [11,15,5,1,1,17,18,2] = [[5,17,12,0,0,18,18,10]] ∧
    prefixPredecessors [5,17,12,0,0,18,18,10] = [[2,18,15,9,9,18,18,14]] ∧
    prefixPredecessors [2,18,15,9,9,18,18,14] = [[1,9,7,9,14,18,18,16]] ∧
    prefixPredecessors [1,9,7,9,14,18,18,16] = [] ∧
    prefixPredecessors [11,15,5,1,1,17,18,11] = [[5,17,12,0,0,18,18,15]] ∧
    prefixPredecessors [5,17,12,0,0,18,18,15] = [[2,18,15,9,9,18,18,17]] ∧
    prefixPredecessors [2,18,15,9,9,18,18,17] = [[1,9,7,9,14,18,18,18]] ∧
    prefixPredecessors [1,9,7,9,14,18,18,18] = [] ∧
    prefixPredecessors [11,15,5,1,10,8,9,2] = [[5,17,12,0,5,4,4,11]] ∧
    prefixPredecessors [5,17,12,0,5,4,4,11] = [[2,18,15,9,12,1,12,5]] ∧
    prefixPredecessors [2,18,15,9,12,1,12,5] = [[1,9,7,9,16,0,6,2],[1,9,7,14,15,10,5,12]] ∧
    prefixPredecessors [1,9,7,9,16,0,6,2] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,5,12] = [] ∧
    prefixPredecessors [11,15,5,1,10,8,18,2] = [[5,17,12,0,5,4,9,1]] ∧
    prefixPredecessors [5,17,12,0,5,4,9,1] = [[2,18,15,9,12,1,9,10],[2,18,15,9,12,1,14,10]] ∧
    prefixPredecessors [2,18,15,9,12,1,9,10] = [[1,9,7,9,16,0,4,15],[1,9,7,14,15,10,4,5],[1,9,7,14,15,10,9,4]] ∧
    prefixPredecessors [1,9,7,9,16,0,4,15] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,4,5] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,9,4] = [] ∧
    prefixPredecessors [2,18,15,9,12,1,14,10] = [[1,9,7,9,16,0,7,5],[1,9,7,14,15,10,6,15]] ∧
    prefixPredecessors [1,9,7,9,16,0,7,5] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,6,15] = [] ∧
    prefixPredecessors [11,15,5,1,10,8,18,11] = [[5,17,12,0,5,4,9,5]] ∧
    prefixPredecessors [5,17,12,0,5,4,9,5] = [[2,18,15,9,12,1,9,12],[2,18,15,9,12,1,14,12]] ∧
    prefixPredecessors [2,18,15,9,12,1,9,12] = [[1,9,7,9,16,0,4,16],[1,9,7,14,15,10,4,6],[1,9,7,14,15,10,9,5]] ∧
    prefixPredecessors [1,9,7,9,16,0,4,16] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,4,6] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,9,5] = [] ∧
    prefixPredecessors [2,18,15,9,12,1,14,12] = [[1,9,7,9,16,0,7,6],[1,9,7,14,15,10,6,16]] ∧
    prefixPredecessors [1,9,7,9,16,0,7,6] = [] ∧
    prefixPredecessors [1,9,7,14,15,10,6,16] = [] ∧
    prefixPredecessors [11,15,5,1,10,17,18,2] = [] := by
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
    prefixPredecessors [11,15,5,1,10,17,18,11] = [] ∧
    prefixPredecessors [11,15,5,10,1,8,9,2] = [[5,17,12,4,10,13,14,0]] ∧
    prefixPredecessors [5,17,12,4,10,13,14,0] = [[2,18,15,11,14,16,6,10]] ∧
    prefixPredecessors [2,18,15,11,14,16,6,10] = [[1,9,7,15,16,17,12,14]] ∧
    prefixPredecessors [1,9,7,15,16,17,12,14] = [] ∧
    prefixPredecessors [11,15,5,10,1,8,18,2] = [[5,17,12,4,10,13,18,10]] ∧
    prefixPredecessors [5,17,12,4,10,13,18,10] = [[2,18,15,11,14,16,8,15]] ∧
    prefixPredecessors [2,18,15,11,14,16,8,15] = [[1,9,7,15,16,17,13,17]] ∧
    prefixPredecessors [1,9,7,15,16,17,13,17] = [] ∧
    prefixPredecessors [11,15,5,10,1,8,18,11] = [[5,17,12,4,10,13,18,15]] ∧
    prefixPredecessors [5,17,12,4,10,13,18,15] = [[2,18,15,11,14,16,8,17]] ∧
    prefixPredecessors [2,18,15,11,14,16,8,17] = [[1,9,7,15,16,17,13,18]] ∧
    prefixPredecessors [1,9,7,15,16,17,13,18] = [] ∧
    prefixPredecessors [11,15,5,10,1,17,18,2] = [[5,17,12,4,10,18,8,11]] ∧
    prefixPredecessors [5,17,12,4,10,18,8,11] = [[2,18,15,11,14,18,13,15]] ∧
    prefixPredecessors [2,18,15,11,14,18,13,15] = [[1,9,7,15,16,18,16,7]] ∧
    prefixPredecessors [1,9,7,15,16,18,16,7] = [] ∧
    prefixPredecessors [11,15,5,10,1,17,18,11] = [[5,17,12,4,10,18,8,15]] ∧
    prefixPredecessors [5,17,12,4,10,18,8,15] = [[2,18,15,11,14,18,13,17]] ∧
    prefixPredecessors [2,18,15,11,14,18,13,17] = [[1,9,7,15,16,18,16,8]] ∧
    prefixPredecessors [1,9,7,15,16,18,16,8] = [] ∧
    prefixPredecessors [11,15,5,10,10,8,9,2] = [[5,17,12,4,15,3,9,11],[5,17,12,4,15,3,14,10]] ∧
    prefixPredecessors [5,17,12,4,15,3,9,11] = [[2,18,15,11,17,1,4,15]] ∧
    prefixPredecessors [2,18,15,11,17,1,4,15] = [[1,9,7,15,18,0,2,7]] ∧
    prefixPredecessors [1,9,7,15,18,0,2,7] = [] ∧
    prefixPredecessors [5,17,12,4,15,3,14,10] = [[2,18,15,11,17,1,7,5]] ∧
    prefixPredecessors [2,18,15,11,17,1,7,5] = [[1,9,7,15,18,0,3,12]] ∧
    prefixPredecessors [1,9,7,15,18,0,3,12] = [] ∧
    prefixPredecessors [11,15,5,10,10,8,18,2] = [] ∧
    prefixPredecessors [11,15,5,10,10,8,18,11] = [] ∧
    prefixPredecessors [11,15,5,10,10,17,18,2] = [[5,17,12,4,15,8,9,1]] ∧
    prefixPredecessors [5,17,12,4,15,8,9,1] = [[2,18,15,11,17,3,9,10],[2,18,15,11,17,3,14,10]] := by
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
    prefixPredecessors [2,18,15,11,17,3,9,10] = [[1,9,7,15,18,1,4,15]] ∧
    prefixPredecessors [1,9,7,15,18,1,4,15] = [] ∧
    prefixPredecessors [2,18,15,11,17,3,14,10] = [[1,9,7,15,18,1,7,5]] ∧
    prefixPredecessors [1,9,7,15,18,1,7,5] = [] ∧
    prefixPredecessors [11,15,5,10,10,17,18,11] = [[5,17,12,4,15,8,9,5]] ∧
    prefixPredecessors [5,17,12,4,15,8,9,5] = [[2,18,15,11,17,3,9,12],[2,18,15,11,17,3,14,12]] ∧
    prefixPredecessors [2,18,15,11,17,3,9,12] = [[1,9,7,15,18,1,4,16]] ∧
    prefixPredecessors [1,9,7,15,18,1,4,16] = [] ∧
    prefixPredecessors [2,18,15,11,17,3,14,12] = [[1,9,7,15,18,1,7,6]] ∧
    prefixPredecessors [1,9,7,15,18,1,7,6] = [] ∧
    prefixPredecessors [11,15,14,1,1,8,9,2] = [[5,17,16,10,0,4,4,11]] ∧
    prefixPredecessors [5,17,16,10,0,4,4,11] = [[2,18,17,14,9,11,11,15]] ∧
    prefixPredecessors [2,18,17,14,9,11,11,15] = [[1,9,8,17,4,5,15,17],[1,9,8,17,9,5,5,17]] ∧
    prefixPredecessors [1,9,8,17,4,5,15,17] = [] ∧
    prefixPredecessors [1,9,8,17,9,5,5,17] = [] ∧
    prefixPredecessors [11,15,14,1,1,8,18,2] = [[5,17,16,10,0,4,9,1]] ∧
    prefixPredecessors [5,17,16,10,0,4,9,1] = [[2,18,17,14,9,11,14,0]] ∧
    prefixPredecessors [2,18,17,14,9,11,14,0] = [[1,9,8,17,9,5,7,0]] ∧
    prefixPredecessors [1,9,8,17,9,5,7,0] = [] ∧
    prefixPredecessors [11,15,14,1,1,8,18,11] = [[5,17,16,10,0,4,9,5]] ∧
    prefixPredecessors [5,17,16,10,0,4,9,5] = [[2,18,17,14,9,11,14,2]] ∧
    prefixPredecessors [2,18,17,14,9,11,14,2] = [[1,9,8,17,4,5,17,0],[1,9,8,17,9,5,7,1]] ∧
    prefixPredecessors [1,9,8,17,4,5,17,0] = [] ∧
    prefixPredecessors [1,9,8,17,9,5,7,1] = [] ∧
    prefixPredecessors [11,15,14,1,1,17,18,2] = [] ∧
    prefixPredecessors [11,15,14,1,1,17,18,11] = [] ∧
    prefixPredecessors [11,15,14,1,10,8,9,2] = [[5,17,16,10,4,14,4,1],[5,17,16,10,4,14,9,0]] ∧
    prefixPredecessors [5,17,16,10,4,14,4,1] = [[2,18,17,14,11,16,11,10]] ∧
    prefixPredecessors [2,18,17,14,11,16,11,10] = [[1,9,8,17,5,8,5,15]] ∧
    prefixPredecessors [1,9,8,17,5,8,5,15] = [] ∧
    prefixPredecessors [5,17,16,10,4,14,9,0] = [] ∧
    prefixPredecessors [11,15,14,1,10,8,18,2] = [[5,17,16,10,4,14,8,11]] := by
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
    prefixPredecessors [5,17,16,10,4,14,8,11] = [[2,18,17,14,11,16,13,15]] ∧
    prefixPredecessors [2,18,17,14,11,16,13,15] = [[1,9,8,17,5,8,6,17]] ∧
    prefixPredecessors [1,9,8,17,5,8,6,17] = [] ∧
    prefixPredecessors [11,15,14,1,10,8,18,11] = [[5,17,16,10,4,14,8,15]] ∧
    prefixPredecessors [5,17,16,10,4,14,8,15] = [[2,18,17,14,11,16,13,17]] ∧
    prefixPredecessors [2,18,17,14,11,16,13,17] = [[1,9,8,17,5,8,6,18]] ∧
    prefixPredecessors [1,9,8,17,5,8,6,18] = [] ∧
    prefixPredecessors [11,15,14,1,10,17,18,2] = [[5,17,16,10,4,18,18,10]] ∧
    prefixPredecessors [5,17,16,10,4,18,18,10] = [[2,18,17,14,11,18,18,14]] ∧
    prefixPredecessors [2,18,17,14,11,18,18,14] = [[1,9,8,17,5,9,9,7]] ∧
    prefixPredecessors [1,9,8,17,5,9,9,7] = [] ∧
    prefixPredecessors [11,15,14,1,10,17,18,11] = [[5,17,16,10,4,18,18,15]] ∧
    prefixPredecessors [5,17,16,10,4,18,18,15] = [[2,18,17,14,11,18,18,17]] ∧
    prefixPredecessors [2,18,17,14,11,18,18,17] = [[1,9,8,17,5,9,9,8]] ∧
    prefixPredecessors [1,9,8,17,5,9,9,8] = [] ∧
    prefixPredecessors [11,15,14,10,1,8,9,2] = [[5,17,16,14,10,3,9,11],[5,17,16,14,10,3,14,10]] ∧
    prefixPredecessors [5,17,16,14,10,3,9,11] = [[2,18,17,16,14,11,4,5],[2,18,17,16,14,11,9,5]] ∧
    prefixPredecessors [2,18,17,16,14,11,4,5] = [[1,9,8,18,6,15,11,12]] ∧
    prefixPredecessors [1,9,8,18,6,15,11,12] = [] ∧
    prefixPredecessors [2,18,17,16,14,11,9,5] = [[1,9,8,18,6,15,14,2]] ∧
    prefixPredecessors [1,9,8,18,6,15,14,2] = [] ∧
    prefixPredecessors [5,17,16,14,10,3,14,10] = [[2,18,17,16,14,11,6,15]] ∧
    prefixPredecessors [2,18,17,16,14,11,6,15] = [[1,9,8,18,6,15,12,17]] ∧
    prefixPredecessors [1,9,8,18,6,15,12,17] = [] ∧
    prefixPredecessors [11,15,14,10,1,8,18,2] = [] ∧
    prefixPredecessors [11,15,14,10,1,8,18,11] = [] ∧
    prefixPredecessors [11,15,14,10,1,17,18,2] = [[5,17,16,14,10,8,9,1]] ∧
    prefixPredecessors [5,17,16,14,10,8,9,1] = [[2,18,17,16,14,13,14,0]] ∧
    prefixPredecessors [2,18,17,16,14,13,14,0] = [[1,9,8,18,6,16,16,9]] ∧
    prefixPredecessors [1,9,8,18,6,16,16,9] = [] ∧
    prefixPredecessors [11,15,14,10,1,17,18,11] = [[5,17,16,14,10,8,9,5]] ∧
    prefixPredecessors [5,17,16,14,10,8,9,5] = [[2,18,17,16,14,13,14,2]] := by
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
    prefixPredecessors [2,18,17,16,14,13,14,2] = [[1,9,8,18,6,16,16,10]] ∧
    prefixPredecessors [1,9,8,18,6,16,16,10] = [] ∧
    prefixPredecessors [11,15,14,10,10,8,9,2] = [[5,17,16,14,14,13,14,0]] ∧
    prefixPredecessors [5,17,16,14,14,13,14,0] = [[2,18,17,16,16,16,6,10]] ∧
    prefixPredecessors [2,18,17,16,16,16,6,10] = [[1,9,8,18,7,18,2,15]] ∧
    prefixPredecessors [1,9,8,18,7,18,2,15] = [] ∧
    prefixPredecessors [11,15,14,10,10,8,18,2] = [[5,17,16,14,14,13,18,10]] ∧
    prefixPredecessors [5,17,16,14,14,13,18,10] = [[2,18,17,16,16,16,8,15]] ∧
    prefixPredecessors [2,18,17,16,16,16,8,15] = [[1,9,8,18,7,18,3,17]] ∧
    prefixPredecessors [1,9,8,18,7,18,3,17] = [] ∧
    prefixPredecessors [11,15,14,10,10,8,18,11] = [[5,17,16,14,14,13,18,15]] ∧
    prefixPredecessors [5,17,16,14,14,13,18,15] = [[2,18,17,16,16,16,8,17]] ∧
    prefixPredecessors [2,18,17,16,16,16,8,17] = [[1,9,8,18,7,18,3,18]] ∧
    prefixPredecessors [1,9,8,18,7,18,3,18] = [] ∧
    prefixPredecessors [11,15,14,10,10,17,18,2] = [[5,17,16,14,14,18,8,11]] ∧
    prefixPredecessors [5,17,16,14,14,18,8,11] = [[2,18,17,16,16,18,13,15]] ∧
    prefixPredecessors [2,18,17,16,16,18,13,15] = [] ∧
    prefixPredecessors [11,15,14,10,10,17,18,11] = [[5,17,16,14,14,18,8,15]] ∧
    prefixPredecessors [5,17,16,14,14,18,8,15] = [[2,18,17,16,16,18,13,17]] ∧
    prefixPredecessors [2,18,17,16,16,18,13,17] = [] ∧
    prefixPredecessors [2,8,11,6,2,14,17,1] = [[1,4,5,13,0,17,8,0]] ∧
    prefixPredecessors [1,4,5,13,0,17,8,0] = [] ∧
    prefixPredecessors [4,17,2,13,5,14,14,13] = [[2,8,11,6,2,17,6,16]] ∧
    prefixPredecessors [2,8,11,6,2,17,6,16] = [[1,4,5,13,0,18,12,17]] ∧
    prefixPredecessors [1,4,5,13,0,18,12,17] = [] ∧
    prefixPredecessors [18,5,1,5,7,2,8,0] = [[9,2,10,12,3,1,4,0]] ∧
    prefixPredecessors [9,2,10,12,3,1,4,0] = [] ∧
    prefixPredecessors [18,5,1,5,7,2,17,0] = [[9,2,10,12,3,1,8,10]] ∧
    prefixPredecessors [9,2,10,12,3,1,8,10] = [[4,11,4,16,1,0,14,4]] ∧
    prefixPredecessors [4,11,4,16,1,0,14,4] = [[2,5,12,7,10,9,16,11]] ∧
    prefixPredecessors [2,5,12,7,10,9,16,11] = [[1,2,16,3,5,4,18,5]] ∧
    prefixPredecessors [1,2,16,3,5,4,18,5] = [] := by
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
    prefixPredecessors [18,5,1,5,7,2,17,9] = [[9,2,10,12,3,1,8,9],[9,2,10,12,3,1,8,14]] ∧
    prefixPredecessors [9,2,10,12,3,1,8,9] = [[4,11,4,16,1,0,14,4],[4,11,4,16,1,0,14,9]] ∧
    prefixPredecessors [4,11,4,16,1,0,14,9] = [[2,5,12,7,10,9,16,14]] ∧
    prefixPredecessors [2,5,12,7,10,9,16,14] = [[1,2,16,3,5,4,18,6]] ∧
    prefixPredecessors [1,2,16,3,5,4,18,6] = [] ∧
    prefixPredecessors [9,2,10,12,3,1,8,14] = [[4,11,4,16,1,0,14,6]] ∧
    prefixPredecessors [4,11,4,16,1,0,14,6] = [[2,5,12,7,10,9,16,12]] ∧
    prefixPredecessors [2,5,12,7,10,9,16,12] = [[1,2,16,3,5,4,18,5]] ∧
    prefixPredecessors [18,5,1,5,7,11,8,0] = [] ∧
    prefixPredecessors [18,5,1,5,7,11,17,0] = [[9,2,10,12,3,5,18,9]] ∧
    prefixPredecessors [9,2,10,12,3,5,18,9] = [] ∧
    prefixPredecessors [18,5,1,5,7,11,17,9] = [[9,2,10,12,3,5,18,14]] ∧
    prefixPredecessors [9,2,10,12,3,5,18,14] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,8,0] = [[9,2,10,12,7,11,3,10]] ∧
    prefixPredecessors [9,2,10,12,7,11,3,10] = [[4,11,4,16,3,5,11,14]] ∧
    prefixPredecessors [4,11,4,16,3,5,11,14] = [[2,5,12,7,11,12,5,7]] ∧
    prefixPredecessors [2,5,12,7,11,12,5,7] = [[1,2,16,3,5,16,2,3]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,3] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,17,0] = [[9,2,10,12,7,11,8,0]] ∧
    prefixPredecessors [9,2,10,12,7,11,8,0] = [] ∧
    prefixPredecessors [18,5,1,5,16,2,17,9] = [[9,2,10,12,7,11,8,4]] ∧
    prefixPredecessors [9,2,10,12,7,11,8,4] = [[4,11,4,16,3,5,14,1]] ∧
    prefixPredecessors [4,11,4,16,3,5,14,1] = [[2,5,12,7,11,12,6,10]] ∧
    prefixPredecessors [2,5,12,7,11,12,6,10] = [[1,2,16,3,5,16,2,15]] ∧
    prefixPredecessors [1,2,16,3,5,16,2,15] = [] ∧
    prefixPredecessors [18,5,1,5,16,11,8,0] = [[9,2,10,12,7,15,13,9]] ∧
    prefixPredecessors [9,2,10,12,7,15,13,9] = [[4,11,4,16,3,7,16,14]] ∧
    prefixPredecessors [4,11,4,16,3,7,16,14] = [[2,5,12,7,11,13,7,17]] ∧
    prefixPredecessors [2,5,12,7,11,13,7,17] = [[1,2,16,3,5,16,13,8]] ∧
    prefixPredecessors [1,2,16,3,5,16,13,8] = [] ∧
    prefixPredecessors [18,5,1,5,16,11,17,0] = [] ∧
    prefixPredecessors [18,5,1,5,16,11,17,9] = [[9,2,10,12,7,15,18,4],[9,2,10,12,7,15,18,9]] := by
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
    prefixPredecessors [9,2,10,12,7,15,18,4] = [] ∧
    prefixPredecessors [9,2,10,12,7,15,18,9] = [] ∧
    prefixPredecessors [18,5,1,14,7,2,8,0] = [] ∧
    prefixPredecessors [18,5,1,14,7,2,17,0] = [[9,2,10,16,13,0,18,9]] ∧
    prefixPredecessors [9,2,10,16,13,0,18,9] = [[4,11,4,18,6,0,9,4]] ∧
    prefixPredecessors [4,11,4,18,6,0,9,4] = [] ∧
    prefixPredecessors [18,5,1,14,7,2,17,9] = [[9,2,10,16,13,0,18,14]] ∧
    prefixPredecessors [9,2,10,16,13,0,18,14] = [[4,11,4,18,6,0,9,7]] ∧
    prefixPredecessors [4,11,4,18,6,0,9,7] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,8,0] = [[9,2,10,16,13,5,4,0]] ∧
    prefixPredecessors [9,2,10,16,13,5,4,0] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,17,0] = [[9,2,10,16,13,5,8,10]] ∧
    prefixPredecessors [9,2,10,16,13,5,8,10] = [[4,11,4,18,6,2,14,4]] ∧
    prefixPredecessors [4,11,4,18,6,2,14,4] = [[2,5,12,8,13,0,17,1]] ∧
    prefixPredecessors [2,5,12,8,13,0,17,1] = [[1,2,16,3,16,9,18,0]] ∧
    prefixPredecessors [1,2,16,3,16,9,18,0] = [] ∧
    prefixPredecessors [18,5,1,14,7,11,17,9] = [[9,2,10,16,13,5,8,9],[9,2,10,16,13,5,8,14]] ∧
    prefixPredecessors [9,2,10,16,13,5,8,9] = [[4,11,4,18,6,2,14,4],[4,11,4,18,6,2,14,9]] ∧
    prefixPredecessors [4,11,4,18,6,2,14,9] = [[2,5,12,8,13,0,17,4],[2,5,12,8,13,0,17,9]] ∧
    prefixPredecessors [2,5,12,8,13,0,17,4] = [[1,2,16,3,16,9,18,1]] ∧
    prefixPredecessors [1,2,16,3,16,9,18,1] = [] ∧
    prefixPredecessors [2,5,12,8,13,0,17,9] = [[1,2,16,3,16,9,18,4],[1,2,16,3,16,9,18,9]] ∧
    prefixPredecessors [1,2,16,3,16,9,18,4] = [] ∧
    prefixPredecessors [1,2,16,3,16,9,18,9] = [] ∧
    prefixPredecessors [9,2,10,16,13,5,8,14] = [[4,11,4,18,6,2,14,6]] ∧
    prefixPredecessors [4,11,4,18,6,2,14,6] = [[2,5,12,8,13,0,17,2]] ∧
    prefixPredecessors [2,5,12,8,13,0,17,2] = [[1,2,16,3,16,9,18,0]] ∧
    prefixPredecessors [18,5,1,14,16,2,8,0] = [[9,2,10,16,17,10,13,9]] ∧
    prefixPredecessors [9,2,10,16,17,10,13,9] = [[4,11,4,18,8,5,6,9],[4,11,4,18,8,5,6,14]] ∧
    prefixPredecessors [4,11,4,18,8,5,6,9] = [[2,5,12,8,14,2,3,4]] ∧
    prefixPredecessors [2,5,12,8,14,2,3,4] = [[1,2,16,3,17,0,11,11]] ∧
    prefixPredecessors [1,2,16,3,17,0,11,11] = [] := by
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
    prefixPredecessors [4,11,4,18,8,5,6,14] = [[2,5,12,8,14,2,3,7]] ∧
    prefixPredecessors [2,5,12,8,14,2,3,7] = [[1,2,16,3,17,0,11,13]] ∧
    prefixPredecessors [1,2,16,3,17,0,11,13] = [] ∧
    prefixPredecessors [18,5,1,14,16,2,17,0] = [] ∧
    prefixPredecessors [18,5,1,14,16,2,17,9] = [[9,2,10,16,17,10,18,4],[9,2,10,16,17,10,18,9]] ∧
    prefixPredecessors [9,2,10,16,17,10,18,4] = [[4,11,4,18,8,5,9,2]] ∧
    prefixPredecessors [4,11,4,18,8,5,9,2] = [[2,5,12,8,14,2,4,11]] ∧
    prefixPredecessors [2,5,12,8,14,2,4,11] = [[1,2,16,3,17,0,12,5]] ∧
    prefixPredecessors [1,2,16,3,17,0,12,5] = [] ∧
    prefixPredecessors [9,2,10,16,17,10,18,9] = [[4,11,4,18,8,5,9,4]] ∧
    prefixPredecessors [4,11,4,18,8,5,9,4] = [[2,5,12,8,14,2,4,12]] ∧
    prefixPredecessors [2,5,12,8,14,2,4,12] = [[1,2,16,3,17,0,12,5]] ∧
    prefixPredecessors [18,5,1,14,16,11,8,0] = [[9,2,10,16,17,15,3,10]] ∧
    prefixPredecessors [9,2,10,16,17,15,3,10] = [[4,11,4,18,8,7,11,14]] ∧
    prefixPredecessors [4,11,4,18,8,7,11,14] = [[2,5,12,8,14,3,5,17]] ∧
    prefixPredecessors [2,5,12,8,14,3,5,17] = [[1,2,16,3,17,1,2,18]] ∧
    prefixPredecessors [1,2,16,3,17,1,2,18] = [] ∧
    prefixPredecessors [18,5,1,14,16,11,17,0] = [[9,2,10,16,17,15,8,0]] ∧
    prefixPredecessors [9,2,10,16,17,15,8,0] = [] ∧
    prefixPredecessors [18,5,1,14,16,11,17,9] = [[9,2,10,16,17,15,8,4]] ∧
    prefixPredecessors [9,2,10,16,17,15,8,4] = [[4,11,4,18,8,7,14,1]] ∧
    prefixPredecessors [4,11,4,18,8,7,14,1] = [[2,5,12,8,14,3,7,0]] ∧
    prefixPredecessors [2,5,12,8,14,3,7,0] = [[1,2,16,3,17,1,3,10]] ∧
    prefixPredecessors [1,2,16,3,17,1,3,10] = [] ∧
    prefixPredecessors [18,5,10,5,7,2,8,0] = [[9,2,15,2,3,11,3,10]] ∧
    prefixPredecessors [9,2,15,2,3,11,3,10] = [[4,11,7,1,1,15,11,4]] ∧
    prefixPredecessors [4,11,7,1,1,15,11,4] = [[2,5,13,10,0,7,15,11]] ∧
    prefixPredecessors [2,5,13,10,0,7,15,11] = [[1,2,16,14,9,13,7,5]] ∧
    prefixPredecessors [1,2,16,14,9,13,7,5] = [] ∧
    prefixPredecessors [18,5,10,5,7,2,17,0] = [[9,2,15,2,3,11,8,0]] ∧
    prefixPredecessors [9,2,15,2,3,11,8,0] = [[4,11,7,1,1,15,13,9]] ∧
    prefixPredecessors [4,11,7,1,1,15,13,9] = [[2,5,13,10,0,7,16,14]] := by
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
    prefixPredecessors [2,5,13,10,0,7,16,14] = [[1,2,16,14,9,13,7,17]] ∧
    prefixPredecessors [1,2,16,14,9,13,7,17] = [] ∧
    prefixPredecessors [18,5,10,5,7,2,17,9] = [[9,2,15,2,3,11,8,4]] ∧
    prefixPredecessors [9,2,15,2,3,11,8,4] = [[4,11,7,1,1,15,13,11]] ∧
    prefixPredecessors [4,11,7,1,1,15,13,11] = [[2,5,13,10,0,7,16,15]] ∧
    prefixPredecessors [2,5,13,10,0,7,16,15] = [[1,2,16,14,9,13,7,17]] ∧
    prefixPredecessors [18,5,10,5,7,11,8,0] = [[9,2,15,2,3,15,13,9]] ∧
    prefixPredecessors [9,2,15,2,3,15,13,9] = [[4,11,7,1,1,17,16,4],[4,11,7,1,1,17,16,9]] ∧
    prefixPredecessors [4,11,7,1,1,17,16,4] = [[2,5,13,10,0,8,18,1]] ∧
    prefixPredecessors [2,5,13,10,0,8,18,1] = [[1,2,16,14,9,13,18,10]] ∧
    prefixPredecessors [1,2,16,14,9,13,18,10] = [] ∧
    prefixPredecessors [4,11,7,1,1,17,16,9] = [[2,5,13,10,0,8,18,4],[2,5,13,10,0,8,18,9]] ∧
    prefixPredecessors [2,5,13,10,0,8,18,4] = [[1,2,16,14,9,13,18,11]] ∧
    prefixPredecessors [1,2,16,14,9,13,18,11] = [] ∧
    prefixPredecessors [2,5,13,10,0,8,18,9] = [[1,2,16,14,9,13,18,14]] ∧
    prefixPredecessors [1,2,16,14,9,13,18,14] = [] ∧
    prefixPredecessors [18,5,10,5,7,11,17,0] = [] ∧
    prefixPredecessors [18,5,10,5,7,11,17,9] = [[9,2,15,2,3,15,18,4],[9,2,15,2,3,15,18,9]] ∧
    prefixPredecessors [9,2,15,2,3,15,18,4] = [[4,11,7,1,1,17,18,11]] ∧
    prefixPredecessors [4,11,7,1,1,17,18,11] = [] ∧
    prefixPredecessors [9,2,15,2,3,15,18,9] = [[4,11,7,1,1,17,18,14]] ∧
    prefixPredecessors [4,11,7,1,1,17,18,14] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,8,0] = [[9,2,15,2,8,1,4,0]] ∧
    prefixPredecessors [9,2,15,2,8,1,4,0] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,17,0] = [[9,2,15,2,8,1,8,10]] ∧
    prefixPredecessors [9,2,15,2,8,1,8,10] = [[4,11,7,1,4,0,14,4]] ∧
    prefixPredecessors [4,11,7,1,4,0,14,4] = [[2,5,13,10,1,10,6,12]] ∧
    prefixPredecessors [2,5,13,10,1,10,6,12] = [[1,2,16,14,10,4,13,5]] ∧
    prefixPredecessors [1,2,16,14,10,4,13,5] = [] ∧
    prefixPredecessors [18,5,10,5,16,2,17,9] = [[9,2,15,2,8,1,8,9],[9,2,15,2,8,1,8,14]] ∧
    prefixPredecessors [9,2,15,2,8,1,8,9] = [[4,11,7,1,4,0,14,4],[4,11,7,1,4,0,14,9]] ∧
    prefixPredecessors [4,11,7,1,4,0,14,9] = [[2,5,13,10,1,10,6,9],[2,5,13,10,1,10,6,14]] := by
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
    prefixPredecessors [2,5,13,10,1,10,6,9] = [[1,2,16,14,10,4,13,4],[1,2,16,14,10,4,13,9]] ∧
    prefixPredecessors [1,2,16,14,10,4,13,4] = [] ∧
    prefixPredecessors [1,2,16,14,10,4,13,9] = [] ∧
    prefixPredecessors [2,5,13,10,1,10,6,14] = [[1,2,16,14,10,4,13,6]] ∧
    prefixPredecessors [1,2,16,14,10,4,13,6] = [] ∧
    prefixPredecessors [9,2,15,2,8,1,8,14] = [[4,11,7,1,4,0,14,6]] ∧
    prefixPredecessors [4,11,7,1,4,0,14,6] = [[2,5,13,10,1,10,6,13]] ∧
    prefixPredecessors [2,5,13,10,1,10,6,13] = [[1,2,16,14,10,4,13,6]] ∧
    prefixPredecessors [18,5,10,5,16,11,8,0] = [] ∧
    prefixPredecessors [18,5,10,5,16,11,17,0] = [[9,2,15,2,8,5,18,9]] ∧
    prefixPredecessors [9,2,15,2,8,5,18,9] = [] ∧
    prefixPredecessors [18,5,10,5,16,11,17,9] = [[9,2,15,2,8,5,18,14]] ∧
    prefixPredecessors [9,2,15,2,8,5,18,14] = [] ∧
    prefixPredecessors [18,5,10,14,7,2,8,0] = [[9,2,15,6,13,10,13,9]] ∧
    prefixPredecessors [9,2,15,6,13,10,13,9] = [[4,11,7,3,6,15,6,4]] ∧
    prefixPredecessors [4,11,7,3,6,15,6,4] = [[2,5,13,11,2,17,12,11]] ∧
    prefixPredecessors [2,5,13,11,2,17,12,11] = [[1,2,16,15,0,18,15,15]] ∧
    prefixPredecessors [1,2,16,15,0,18,15,15] = [] ∧
    prefixPredecessors [18,5,10,14,7,2,17,0] = [] ∧
    prefixPredecessors [18,5,10,14,7,2,17,9] = [[9,2,15,6,13,10,18,4],[9,2,15,6,13,10,18,9]] ∧
    prefixPredecessors [9,2,15,6,13,10,18,4] = [[4,11,7,3,6,15,8,12]] ∧
    prefixPredecessors [4,11,7,3,6,15,8,12] = [[2,5,13,11,2,17,13,15]] ∧
    prefixPredecessors [2,5,13,11,2,17,13,15] = [[1,2,16,15,0,18,16,7]] ∧
    prefixPredecessors [1,2,16,15,0,18,16,7] = [] ∧
    prefixPredecessors [9,2,15,6,13,10,18,9] = [[4,11,7,3,6,15,8,9],[4,11,7,3,6,15,8,14]] ∧
    prefixPredecessors [4,11,7,3,6,15,8,9] = [[2,5,13,11,2,17,13,14]] ∧
    prefixPredecessors [2,5,13,11,2,17,13,14] = [[1,2,16,15,0,18,16,6]] ∧
    prefixPredecessors [1,2,16,15,0,18,16,6] = [] ∧
    prefixPredecessors [4,11,7,3,6,15,8,14] = [[2,5,13,11,2,17,13,16]] ∧
    prefixPredecessors [2,5,13,11,2,17,13,16] = [[1,2,16,15,0,18,16,7]] ∧
    prefixPredecessors [18,5,10,14,7,11,8,0] = [[9,2,15,6,13,15,3,10]] ∧
    prefixPredecessors [9,2,15,6,13,15,3,10] = [[4,11,7,3,6,17,11,4]] := by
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

#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_00
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_01
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_02
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_03
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_04
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_05
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_06
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_07
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_08
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_09
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_10
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_11
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_12
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_13
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_14
#print axioms Actual196CommonHeadEighteenThirdSavedRows01.rows_15

end Actual196CommonHeadEighteenThirdSavedRows01
