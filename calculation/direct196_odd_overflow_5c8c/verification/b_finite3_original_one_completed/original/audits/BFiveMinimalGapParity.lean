import P196.Direct196Overflow.BFiveMinimalGapParity

namespace Direct196Overflow.BFiveMinimalGapParity
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false

example  :
    startCheck=true := by
  exact finite_start_included

#print axioms finite_start_included

example  :
    evenZeroCheck=true ∧ oddZeroCheck=true := by
  exact finite_zero_parity_closed

#print axioms finite_zero_parity_closed

example  :
    oddBoundaryCheck=true ∧ evenBoundaryCheck=true := by
  exact finite_boundary_checks

#print axioms finite_boundary_checks

example (n : Nat) (s : List State) (h : ZeroReach n s) :
    s∈parityStates n := by
  exact zero_reach_parity n s h

#print axioms zero_reach_parity

example (n : Nat) (s : List State) (z : List Nat × List State)
    (hr : ZeroReach n s) (hz : z∈productStep s 11)
    (hc : oddCentreTest z.2=true) :
    n%2=0 := by
  exact smallest_odd_centre_requires_even n s z hr hz hc

#print axioms smallest_odd_centre_requires_even

example (n : Nat) (s : List State) (z w : List Nat × List State)
    (hr : ZeroReach n s) (hz : z∈productStep s 11)
    (hw : w∈productStep z.2 11) (hc : evenCentreTest w.2=true) :
    False := by
  exact smallest_even_centre_impossible n s z w hr hz hw hc

#print axioms smallest_even_centre_impossible

end Direct196Overflow.BFiveMinimalGapParity
