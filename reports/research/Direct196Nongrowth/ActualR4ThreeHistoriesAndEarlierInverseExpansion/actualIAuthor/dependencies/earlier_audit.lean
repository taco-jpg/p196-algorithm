import P196.Direct196Nongrowth.FourEarlierPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourEarlierPredecessors

example : earlierRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ earlierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ earlierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ earlierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 4 :=
  parent_outer_four p q hp hq

#print axioms Direct196Nongrowth.FourEarlierPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierPredecessors.parent_outer_four
