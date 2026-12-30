import P196.Actual196C2BOneHNineZeroReturnNinthCoupling

open DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneInnerNineSeventhCoupling
open Actual196C2BOneHNineZeroReturnEighthCoupling
open Actual196C2BOneHNineZeroReturnNinthScalar
open Actual196C2BOneHNineZeroReturnNinthCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (T K L M s k : Nat) (R H U Q P F A E D S : Nat → Nat)
    (_old : HNineOuterEighthRestriction T K L M s k R H U Q P F A E D S),
    HNineOuterNinthRestriction T K L M s k R H U Q P F A E D S :=
  Actual196C2BOneHNineZeroReturnNinthCoupling.hnine_outer_ninth_restriction

#check Actual196C2BOneHNineZeroReturnNinthCoupling.hnine_outer_ninth_restriction
#print axioms Actual196C2BOneHNineZeroReturnNinthCoupling.hnine_outer_ninth_restriction


#check @Actual196C2BOneHNineZeroReturnNinthCoupling.hnine_outer_ninth_restriction
