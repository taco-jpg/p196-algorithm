import P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite
open SevenColumn
open Direct196Overflow.COneAOneG42EightGrandparentsFinite
set_option autoImplicit false

example : EightJHeads =
  [[14,2,8,9,4,3,17],
   [14,2,8,9,4,12,17],
   [14,2,8,18,4,3,17],
   [14,11,8,9,4,3,17],
   [14,11,8,18,4,12,17],
   [14,11,17,18,4,12,17],
   [14,11,17,18,13,3,17],
   [14,11,17,18,13,12,17]] := rfl
#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.EightJHeads

example (w : List Nat) : filteredPredecessors w =
  (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome := rfl
#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.filteredPredecessors

example (g a b c d e : List Nat)
    (hg : g ∈ filteredPredecessors [5,7,10,17,13,7,11])
    (tail : g.getD 6 0=17)
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c)
    (he : e ∈ filteredPredecessors d) :
    g ∈ EightJHeads :=
  Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back g a b c d e hg tail ha hb hc hd he
#print axioms Direct196Overflow.COneAOneG42EightGrandparentsFinite.eight_of_five_back
