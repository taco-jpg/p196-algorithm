import P196.Agent104P620Witness.PrefixInverse

/-!
Exact saved inverse equalities from the unresolved parent-eight route.
These rows are data certificates only. No actual orbit occurrence,
complete inverse closure, reflection closure, or exclusion is asserted.
Each equality is checked by the Lean kernel when this source first runs.
-/
namespace Actual196C2BOneHNineParentEightFailedRouteChunk02

open SevenColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem saved_rows :
    prefixPredecessors [9,13,17,3,2,7,8,3] = [[4,16,18,1,1,3,14,1]] ∧
    prefixPredecessors [9,13,17,3,2,7,8,12] = [[4,16,18,1,1,3,14,5]] ∧
    prefixPredecessors [9,13,17,3,2,7,17,3] = [[4,16,18,1,1,3,18,11]] ∧
    prefixPredecessors [9,13,17,3,2,7,17,12] = [[4,16,18,1,1,3,18,15]] ∧
    prefixPredecessors [9,13,17,3,2,16,8,3] = [[4,16,18,1,1,8,4,1]] ∧
    prefixPredecessors [9,13,17,3,2,16,8,12] = [[4,16,18,1,1,8,4,6]] ∧ True := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  all_goals decide +kernel

#print axioms saved_rows

end Actual196C2BOneHNineParentEightFailedRouteChunk02
