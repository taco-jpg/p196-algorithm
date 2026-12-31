import P196.Agent104P620Witness.PrefixInverse

/-!
Complete ordered inverse equalities from five already saved terminal a=1 packets.
These exact 386 distinct inputs are not re-enumerated by an external search.
The literal equalities are proved by the Lean kernel. An actual-orbit
exclusion is asserted only for the separately certified twelve-node subgraph.
-/
namespace Actual196C2BOneTerminalAOneSavedRows03

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem rows_00 :
    prefixPredecessors [3,12,13,4,4,4] = [[1,16,6,2,2,2],[12,18,4,0,4,0],[12,18,4,0,13,0],[12,18,4,0,13,9],[12,18,13,0,4,0],[12,18,13,0,13,0],[12,18,13,0,13,9],[12,18,13,9,13,0],[12,18,13,9,13,9]] ∧
    prefixPredecessors [3,12,13,9,3,14] = [[1,16,6,4,11,16]] := by
  exact ⟨(by decide +kernel), (by decide +kernel)⟩

#print axioms Actual196C2BOneTerminalAOneSavedRows03.rows_00

end Actual196C2BOneTerminalAOneSavedRows03
