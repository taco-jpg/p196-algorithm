import P196.Direct196Nongrowth.FirstJSixColumnSecondDescendants

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FirstJSixColumnSecondDescendants

example : frontierRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 17] :=
  parent_outer_allowed p q hp hq

#print axioms Direct196Nongrowth.FirstJSixColumnSecondDescendants.checked_rows
#print axioms Direct196Nongrowth.FirstJSixColumnSecondDescendants.predecessor_supported
#print axioms Direct196Nongrowth.FirstJSixColumnSecondDescendants.parent_outer_allowed
