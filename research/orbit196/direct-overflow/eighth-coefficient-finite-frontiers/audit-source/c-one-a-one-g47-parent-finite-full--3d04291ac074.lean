import P196.Direct196Overflow.COneAOneG47ParentFinite
open SevenColumn
open Direct196Overflow.COneAOneG47ParentFinite
set_option autoImplicit false
example : FourParentHeads = [[14,2,8,9,8,9,6],
   [14,2,8,18,8,18,6],
   [14,2,8,18,8,18,15],
   [14,11,17,18,8,9,6]] := rfl
example (w : List Nat) :
    filteredPredecessors w =
      ((fastPrefixPredecessors w).filter fun v =>
        (Agent124.CodeCert.lookupC Agent124.FwdW3.fset
          (SevenColumn.Certificate.wordCode (v.take 3))).isSome) := rfl
example (j a b c : List Nat)
    (hj : j ∈ filteredPredecessors [5,7,10,17,17,17,15])
    (ha : a ∈ filteredPredecessors j)
    (hb : b ∈ filteredPredecessors a)
    (hc : c ∈ filteredPredecessors b) :
    j ∈ FourParentHeads :=
  Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back j a b c hj ha hb hc
#print axioms Direct196Overflow.COneAOneG47ParentFinite.FourParentHeads
#print axioms Direct196Overflow.COneAOneG47ParentFinite.filteredPredecessors
#print axioms Direct196Overflow.COneAOneG47ParentFinite.four_of_three_back
