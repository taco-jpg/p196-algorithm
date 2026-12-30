import P196.Actual196C2BOneHNineParentEightFailedRouteChunk02

open SevenColumn
open Actual196C2BOneHNineParentEightFailedRouteChunk02

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : prefixPredecessors [9,13,17,3,2,7,8,3] = [[4,16,18,1,1,3,14,1]] ∧
    prefixPredecessors [9,13,17,3,2,7,8,12] = [[4,16,18,1,1,3,14,5]] ∧
    prefixPredecessors [9,13,17,3,2,7,17,3] = [[4,16,18,1,1,3,18,11]] ∧
    prefixPredecessors [9,13,17,3,2,7,17,12] = [[4,16,18,1,1,3,18,15]] ∧
    prefixPredecessors [9,13,17,3,2,16,8,3] = [[4,16,18,1,1,8,4,1]] ∧
    prefixPredecessors [9,13,17,3,2,16,8,12] = [[4,16,18,1,1,8,4,6]] ∧ True :=
  Actual196C2BOneHNineParentEightFailedRouteChunk02.saved_rows

#check Actual196C2BOneHNineParentEightFailedRouteChunk02.saved_rows
#print axioms Actual196C2BOneHNineParentEightFailedRouteChunk02.saved_rows
