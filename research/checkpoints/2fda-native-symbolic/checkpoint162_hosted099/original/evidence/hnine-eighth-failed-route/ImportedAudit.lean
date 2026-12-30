import P196.Actual196C2BOneHNineEighthFailedRoute

open SevenColumn
open Actual196C2BOneHNineEighthFailedRoute

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (entry : List Nat × List (List Nat))
    (_h : entry ∈ recordedInverseRows),
    prefixPredecessors entry.1=entry.2 :=
  Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows

#check Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
#print axioms Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows

example : prefixPredecessors [10,4,16,3,4,1,9,0] ≠ [] :=
  Actual196C2BOneHNineEighthFailedRoute.root_is_not_terminal

#check Actual196C2BOneHNineEighthFailedRoute.root_is_not_terminal
#print axioms Actual196C2BOneHNineEighthFailedRoute.root_is_not_terminal

example : recordedOpenFrontier ≠ [] :=
  Actual196C2BOneHNineEighthFailedRoute.retained_frontier_nonempty

#check Actual196C2BOneHNineEighthFailedRoute.retained_frontier_nonempty
#print axioms Actual196C2BOneHNineEighthFailedRoute.retained_frontier_nonempty

#check @Actual196C2BOneHNineEighthFailedRoute.recorded_inverse_rows
#check @Actual196C2BOneHNineEighthFailedRoute.root_is_not_terminal
#check @Actual196C2BOneHNineEighthFailedRoute.retained_frontier_nonempty
