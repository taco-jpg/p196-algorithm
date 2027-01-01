import P196.Actual196FifteenNineTwelveUpperFourthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstFamilyZeroSixthUpperHead
open Actual196FifteenNineTwelveUpperFourthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FifteenNineTwelveUpperFourthObstruction.actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
example
    (t L Z : Nat) (d : Nat → Nat) (hL : 7≤L) (hZ2 : 2≤Z) (hZ7 : Z≤7)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[15,9,12,14,10,9,Z]) : False :=
  Actual196FifteenNineTwelveUpperFourthObstruction.actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
    t L Z d hL hZ2 hZ7 hd hp
#print axioms Actual196FifteenNineTwelveUpperFourthObstruction.actual_fifteen_nine_twelve_fourteen_small_seventh_impossible

#check @Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth
example
    (t L T : Nat) (d : Nat → Nat)
    (old : UpperHeadZeroSixthHistory t L T d) :
    LowerFourthZeroSixthHistory t L T d :=
  Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth t L T d old
#print axioms Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth

#check @Actual196FifteenNineTwelveUpperFourthObstruction.actual_fifteen_nine_twelve_fourteen_small_seventh_impossible
#check @Actual196FifteenNineTwelveUpperFourthObstruction.refine_zero_sixth_lower_fourth
