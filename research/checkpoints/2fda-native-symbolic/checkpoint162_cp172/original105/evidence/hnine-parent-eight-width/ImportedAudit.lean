import P196.Actual196C2BOneHNineParentEightWidth

open DecimalDigits SevenColumnProjection
open Actual196C2BOneHNineParentEightWidth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L a b s : Nat) (d : Nat → Nat)
    (_hL : 8≤L)
    (_hp : wordPrefix (columnSum d L) 8=
      [9,14,2+9*a,5+9*b,4+9*s,5,9,11]),
    16≤L :=
  Actual196C2BOneHNineParentEightWidth.hnine_parent_eight_width_at_least_sixteen

#check Actual196C2BOneHNineParentEightWidth.hnine_parent_eight_width_at_least_sixteen
#print axioms Actual196C2BOneHNineParentEightWidth.hnine_parent_eight_width_at_least_sixteen


#check @Actual196C2BOneHNineParentEightWidth.hnine_parent_eight_width_at_least_sixteen
