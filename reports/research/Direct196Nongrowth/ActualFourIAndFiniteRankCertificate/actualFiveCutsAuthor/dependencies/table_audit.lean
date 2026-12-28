import P196.Direct196Nongrowth.FourEarlierBranchPredecessors

set_option autoImplicit false

open SevenColumn
open Direct196Nongrowth.FourEarlierBranchPredecessors

example :
    branchRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat) (hp : p ∈ branchTargets)
    (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ branchPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat) (hp : p ∈ branchTargets)
    (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 2 ∨ q.headD 0 = 13 :=
  parent_outer_two_or_thirteen p q hp hq

#print axioms Direct196Nongrowth.FourEarlierBranchPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierBranchPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierBranchPredecessors.parent_outer_two_or_thirteen
