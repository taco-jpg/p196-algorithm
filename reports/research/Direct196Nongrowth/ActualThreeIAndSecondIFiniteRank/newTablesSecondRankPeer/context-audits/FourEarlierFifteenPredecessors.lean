import P196.Direct196Nongrowth.FourEarlierFifteenPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourEarlierFifteenPredecessors

example : fifteenRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ fifteenTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fifteenPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ fifteenTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 1 ∨ q.headD 0 = 6 :=
  parent_outer_one_or_six p q hp hq

#print axioms Direct196Nongrowth.FourEarlierFifteenPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierFifteenPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierFifteenPredecessors.parent_outer_one_or_six
