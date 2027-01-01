import P196.Actual196FirstFamilyLowerFourthSixAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FifteenNineTwelveUpperFourthObstruction
open Actual196FirstFamilyLowerFourthSixAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual
example
    (t L T : Nat) (d : Nat → Nat)
    (old : LowerFourthZeroSixthHistory t L T d) :
    LowerFourthSixActualHistory t L T d := by
  exact @Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual t L T d old
#print axioms Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual

#check @Actual196FirstFamilyLowerFourthSixAncestor.refine_lower_fourth_six_actual
