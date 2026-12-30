import P196.Actual196C2BOneJZeroFirstGrowingEighthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthScalar
open Actual196C2BOneJZeroFirstGrowingEighthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_h : FirstGrowingEighthFrame L N M V v I H G F E A P C),
  FirstGrowingEighthRestriction L N M V v I H G F E A P C :=
  Actual196C2BOneJZeroFirstGrowingEighthCoupling.first_growing_eighth_from_same_maps

#check Actual196C2BOneJZeroFirstGrowingEighthCoupling.first_growing_eighth_from_same_maps
#print axioms Actual196C2BOneJZeroFirstGrowingEighthCoupling.first_growing_eighth_from_same_maps

