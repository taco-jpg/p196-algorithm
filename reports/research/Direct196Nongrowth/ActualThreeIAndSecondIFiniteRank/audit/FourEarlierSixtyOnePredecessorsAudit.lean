import P196.Direct196Nongrowth.FourEarlierSixtyOnePredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourEarlierSixtyOnePredecessors

example : frontierRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [1, 2, 8, 9, 11] :=
  parent_outer_allowed p q hp hq

#print axioms Direct196Nongrowth.FourEarlierSixtyOnePredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierSixtyOnePredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierSixtyOnePredecessors.parent_outer_allowed
