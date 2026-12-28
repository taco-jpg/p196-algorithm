import P196.Direct196Nongrowth.FifthBoundaryPredecessors

set_option autoImplicit false
set_option Elab.async false

open SevenColumn
open Direct196Nongrowth.FifthBoundaryPredecessors

example :
    boundaryRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ boundaryTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ boundaryPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ nineTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 4 :=
  nine_parent_outer_four p q hp hq

#print axioms Direct196Nongrowth.FifthBoundaryPredecessors.checked_rows
#print axioms Direct196Nongrowth.FifthBoundaryPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FifthBoundaryPredecessors.nine_parent_outer_four
