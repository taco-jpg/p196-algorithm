import P196.Actual196C2BOneHNineParentEightFailedRoute

open SevenColumn
open Actual196C2BOneHNineParentEightFailedRoute

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (entry : List Nat × List (List Nat))
    (h : entry ∈ recordedInverseRows),
    prefixPredecessors entry.1=entry.2 :=
  Actual196C2BOneHNineParentEightFailedRoute.recorded_inverse_rows

example : ∀ (p : List Nat) (_hp : p ∈ remainingParentRoots),
    prefixPredecessors p ≠ [] :=
  Actual196C2BOneHNineParentEightFailedRoute.remaining_roots_have_predecessors

example : unexpandedSavedFrontier ≠ [] :=
  Actual196C2BOneHNineParentEightFailedRoute.saved_frontier_nonempty

#check Actual196C2BOneHNineParentEightFailedRoute.recorded_inverse_rows
#print axioms Actual196C2BOneHNineParentEightFailedRoute.recorded_inverse_rows
#check Actual196C2BOneHNineParentEightFailedRoute.remaining_roots_have_predecessors
#print axioms Actual196C2BOneHNineParentEightFailedRoute.remaining_roots_have_predecessors
#check Actual196C2BOneHNineParentEightFailedRoute.saved_frontier_nonempty
#print axioms Actual196C2BOneHNineParentEightFailedRoute.saved_frontier_nonempty
