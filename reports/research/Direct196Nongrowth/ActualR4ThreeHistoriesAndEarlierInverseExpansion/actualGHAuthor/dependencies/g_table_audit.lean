import P196.Direct196Nongrowth.FourGrowingPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourGrowingPredecessors

example : growingRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ growingTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ growingPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ growingTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 9 :=
  parent_outer_nine p q hp hq

#print axioms Direct196Nongrowth.FourGrowingPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourGrowingPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourGrowingPredecessors.parent_outer_nine
