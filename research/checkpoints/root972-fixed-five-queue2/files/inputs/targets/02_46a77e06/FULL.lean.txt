import P196.Direct196Overflow.COneAOneFiveParentFinite
open SevenColumn
open Direct196Overflow.COneAOneFiveParentFinite
set_option autoImplicit false
example :
    Direct196Overflow.COneAOneFiveParentFinite.FiveParentHeads = [[10,6,10,7,7,7,11],
   [10,15,1,16,7,16,2],
   [10,15,1,16,16,7,11],
   [10,15,1,16,16,16,2],
   [10,15,1,16,16,16,11]] := rfl
example (w : List Nat) :
    Direct196Overflow.COneAOneFiveParentFinite.filteredPredecessors w = (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome := rfl
example (g a b c d : List Nat)
    (hg : g ∈ filteredPredecessors [1,7,7,8,14,14,9])
    (ha : a ∈ filteredPredecessors g)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    g ∈ FiveParentHeads :=
  Direct196Overflow.COneAOneFiveParentFinite.five_of_four_back g a b c d hg ha hb hc hd
#print axioms Direct196Overflow.COneAOneFiveParentFinite.FiveParentHeads
#print axioms Direct196Overflow.COneAOneFiveParentFinite.filteredPredecessors
#print axioms Direct196Overflow.COneAOneFiveParentFinite.five_of_four_back
