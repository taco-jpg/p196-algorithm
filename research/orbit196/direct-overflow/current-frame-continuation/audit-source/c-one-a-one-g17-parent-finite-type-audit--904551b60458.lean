import P196.Direct196Overflow.COneAOneG17ParentFinite
open SevenColumn
open Direct196Overflow.COneAOneG17ParentFinite
set_option autoImplicit false
example :
    Direct196Overflow.COneAOneG17ParentFinite.EightParentHeads = [[9,16,12,4,3,4,7],
   [9,16,12,4,3,4,16],
   [9,16,12,4,3,13,7],
   [9,16,12,4,3,13,16],
   [9,16,12,4,12,4,7],
   [9,16,12,4,12,4,16],
   [9,16,12,13,12,4,7],
   [9,16,12,13,12,13,16]] := rfl
example (w : List Nat) :
    Direct196Overflow.COneAOneG17ParentFinite.filteredPredecessors w = (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome := rfl
example (g a b c d : List Nat)
    (hg : g ∈ filteredPredecessors [10,6,10,7,7,7,11])
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    g ∈ EightParentHeads :=
  Direct196Overflow.COneAOneG17ParentFinite.eight_of_four_back g a b c d hg ha hb hc hd
#print axioms Direct196Overflow.COneAOneG17ParentFinite.EightParentHeads
#print axioms Direct196Overflow.COneAOneG17ParentFinite.filteredPredecessors
#print axioms Direct196Overflow.COneAOneG17ParentFinite.eight_of_four_back
