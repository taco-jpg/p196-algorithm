import P196.Actual196C2BOneInnerNineSeventhCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhScalar
open Actual196C2BOneInnerNineSeventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat)
    (_h : SameHNineReturnFrame T K L M s k R H U Q P F A E D S),
    HNineSeventhEighthRestriction T K L M s k R H U Q P F A E D S :=
  Actual196C2BOneInnerNineSeventhCoupling.hnine_return_seventh_eighth_restriction

#check Actual196C2BOneInnerNineSeventhCoupling.hnine_return_seventh_eighth_restriction
#print axioms Actual196C2BOneInnerNineSeventhCoupling.hnine_return_seventh_eighth_restriction

#check @Actual196C2BOneInnerNineSeventhCoupling.hnine_return_seventh_eighth_restriction
