import P196.Actual196C2BOneHNineOuterSeventhCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneHNineOuterSeventhScalar
open Actual196C2BOneHNineOuterSeventhCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (T K L M s k : Nat)
    (R H U Q P F A E D S : Nat → Nat)
    (_old : HNineSeventhEighthRestriction T K L M s k R H U Q P F A E D S),
    HNineOuterSeventhRestriction T K L M s k R H U Q P F A E D S :=
  Actual196C2BOneHNineOuterSeventhCoupling.hnine_outer_seventh_restriction

#check Actual196C2BOneHNineOuterSeventhCoupling.hnine_outer_seventh_restriction
#print axioms Actual196C2BOneHNineOuterSeventhCoupling.hnine_outer_seventh_restriction

#check @Actual196C2BOneHNineOuterSeventhCoupling.hnine_outer_seventh_restriction
