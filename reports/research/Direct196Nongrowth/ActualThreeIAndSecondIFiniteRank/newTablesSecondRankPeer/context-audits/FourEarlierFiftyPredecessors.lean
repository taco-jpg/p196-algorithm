import P196.Direct196Nongrowth.FourEarlierFiftyPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourEarlierFiftyPredecessors

example : fiftyRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ fiftyTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fiftyPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ fiftyTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 1 ∨ q.headD 0 = 5 ∨ q.headD 0 = 7 ∨ q.headD 0 = 9 :=
  parent_outer_one_five_seven_or_nine p q hp hq

#print axioms Direct196Nongrowth.FourEarlierFiftyPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierFiftyPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierFiftyPredecessors.parent_outer_one_five_seven_or_nine
