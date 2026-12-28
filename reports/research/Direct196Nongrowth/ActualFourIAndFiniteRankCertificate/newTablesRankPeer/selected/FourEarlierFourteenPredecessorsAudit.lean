import P196.Direct196Nongrowth.FourEarlierFourteenPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FourEarlierFourteenPredecessors

example : fourteenRows.all
    (fun row => decide (prefixPredecessors row.1 = row.2)) = true :=
  checked_rows

example (p q : List Nat)
    (hp : p ∈ fourteenTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fourteenPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ fourteenTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 3 ∨ q.headD 0 = 10 ∨ q.headD 0 = 15 :=
  parent_outer_three_ten_or_fifteen p q hp hq

#print axioms Direct196Nongrowth.FourEarlierFourteenPredecessors.checked_rows
#print axioms Direct196Nongrowth.FourEarlierFourteenPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FourEarlierFourteenPredecessors.parent_outer_three_ten_or_fifteen
