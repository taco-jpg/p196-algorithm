import P196.Direct196Overflow.COneAOneLiveParentFinite
open SevenColumn
open Direct196Overflow.COneAOneLiveParentFinite
set_option autoImplicit false
example :
    Direct196Overflow.COneAOneLiveParentFinite.LiveParentHeads = [[14,2,8,9,8,5,0],
   [14,11,17,18,8,14,0],
   [14,11,17,18,17,5,0]] := rfl
example (w : List Nat) :
    Direct196Overflow.COneAOneLiveParentFinite.filteredPredecessors w = (fastPrefixPredecessors w).filter fun v =>
    (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode (v.take 3))).isSome := rfl
example (w : List Nat)
    (member : w ∈ fastPrefixPredecessors [10,15,1,16,16,7,11]) :
    w = [5,7,10,17,17,13,5] :=
  Direct196Overflow.COneAOneLiveParentFinite.raw_growing_parent w member
example (a b c d : List Nat)
    (ha : a ∈ filteredPredecessors [5,7,10,17,17,13,5])
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b)
    (hd : d ∈ filteredPredecessors c) :
    a ∈ LiveParentHeads :=
  Direct196Overflow.COneAOneLiveParentFinite.live_of_three_back a b c d ha hb hc hd
#print axioms Direct196Overflow.COneAOneLiveParentFinite.LiveParentHeads
#print axioms Direct196Overflow.COneAOneLiveParentFinite.filteredPredecessors
#print axioms Direct196Overflow.COneAOneLiveParentFinite.raw_growing_parent
#print axioms Direct196Overflow.COneAOneLiveParentFinite.live_of_three_back
