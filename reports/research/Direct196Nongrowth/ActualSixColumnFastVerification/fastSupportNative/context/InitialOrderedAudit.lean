import P196.Direct196Nongrowth.FirstJSixColumnPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FirstJSixColumnPredecessors

example : frontierRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [3, 15] :=
  parent_outer_allowed p q hp hq

#print axioms Direct196Nongrowth.FirstJSixColumnPredecessors.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FirstJSixColumnPredecessors.parent_outer_allowed
