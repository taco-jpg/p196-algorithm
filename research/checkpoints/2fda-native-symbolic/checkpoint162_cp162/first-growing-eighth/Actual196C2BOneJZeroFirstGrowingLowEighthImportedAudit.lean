import P196.Actual196C2BOneJZeroFirstGrowingLowEighth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred
open Actual196C2BOneJZeroFirstGrowingLowEighth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L x y : Nat) (d : Nat → Nat)
    (_hL : 8≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 8=[1,3,6,8,13,17,x,y])
    (_hxy : (x=16 ∧ y≤4) ∨ (x=17 ∧ y≤7)),
  False :=
  Actual196C2BOneJZeroFirstGrowingLowEighth.actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible

#check Actual196C2BOneJZeroFirstGrowingLowEighth.actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible
#print axioms Actual196C2BOneJZeroFirstGrowingLowEighth.actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible

