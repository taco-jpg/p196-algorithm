import P196.Direct196Nongrowth.FirstJSixColumnFastPredecessors

set_option autoImplicit false
set_option Elab.async false
open SevenColumn
open Direct196Nongrowth.FirstJSixColumnFastPredecessors

example : frontierRows.all (fun row =>
    (fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true :=
  checked_coverage

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs :=
  predecessor_supported p q hp hq

example (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [3, 15] :=
  parent_outer_allowed p q hp hq

#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.checked_coverage
#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.FirstJSixColumnFastPredecessors.parent_outer_allowed
