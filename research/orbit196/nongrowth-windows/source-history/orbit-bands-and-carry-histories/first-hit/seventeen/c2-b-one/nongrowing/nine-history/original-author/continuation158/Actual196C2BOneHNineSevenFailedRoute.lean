import P196.Agent104P620Witness.PrefixInverse

/-!
A failed-route certificate for the seven retained visible inverse links.
The bounded exploration reported an open frontier; its complete 512-row
snapshot was lost before publication during a shared-runtime reset.
Only these exact visible links are retained here. No table closure, rank,
actual orbit, full admissible word, or canonical witness is asserted.
No inverse exploration was repeated to prepare this source.
-/
namespace Actual196C2BOneHNineSevenFailedRoute

open SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def retainedVisiblePath : List (List Nat) :=
  [[10,4,7,7,9,9,15],
   [9,14,11,5,4,5,9],
   [4,17,5,2,12,2,4],
   [2,8,12,10,15,10,11],
   [1,4,6,5,7,15,5],
   [10,3,3,2,5,9,15],
   [5,1,11,10,12,4,7],
   [2,10,15,4,16,1,13]]

theorem seven_visible_predecessor_links :
    [9,14,11,5,4,5,9] ∈ prefixPredecessors [10,4,7,7,9,9,15] ∧
    [4,17,5,2,12,2,4] ∈ prefixPredecessors [9,14,11,5,4,5,9] ∧
    [2,8,12,10,15,10,11] ∈ prefixPredecessors [4,17,5,2,12,2,4] ∧
    [1,4,6,5,7,15,5] ∈ prefixPredecessors [2,8,12,10,15,10,11] ∧
    [10,3,3,2,5,9,15] ∈ prefixPredecessors [1,4,6,5,7,15,5] ∧
    [5,1,11,10,12,4,7] ∈ prefixPredecessors [10,3,3,2,5,9,15] ∧
    [2,10,15,4,16,1,13] ∈ prefixPredecessors [5,1,11,10,12,4,7] := by
  decide +kernel

#print axioms seven_visible_predecessor_links

end Actual196C2BOneHNineSevenFailedRoute
