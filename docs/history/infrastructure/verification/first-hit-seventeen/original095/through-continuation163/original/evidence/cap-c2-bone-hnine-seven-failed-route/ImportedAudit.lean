import P196.Actual196C2BOneHNineSevenFailedRoute

open SevenColumn
open Actual196C2BOneHNineSevenFailedRoute

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : [9,14,11,5,4,5,9] ∈ prefixPredecessors [10,4,7,7,9,9,15] ∧
    [4,17,5,2,12,2,4] ∈ prefixPredecessors [9,14,11,5,4,5,9] ∧
    [2,8,12,10,15,10,11] ∈ prefixPredecessors [4,17,5,2,12,2,4] ∧
    [1,4,6,5,7,15,5] ∈ prefixPredecessors [2,8,12,10,15,10,11] ∧
    [10,3,3,2,5,9,15] ∈ prefixPredecessors [1,4,6,5,7,15,5] ∧
    [5,1,11,10,12,4,7] ∈ prefixPredecessors [10,3,3,2,5,9,15] ∧
    [2,10,15,4,16,1,13] ∈ prefixPredecessors [5,1,11,10,12,4,7] :=
  Actual196C2BOneHNineSevenFailedRoute.seven_visible_predecessor_links

#check Actual196C2BOneHNineSevenFailedRoute.seven_visible_predecessor_links
#print axioms Actual196C2BOneHNineSevenFailedRoute.seven_visible_predecessor_links

#check @Actual196C2BOneHNineSevenFailedRoute.seven_visible_predecessor_links
