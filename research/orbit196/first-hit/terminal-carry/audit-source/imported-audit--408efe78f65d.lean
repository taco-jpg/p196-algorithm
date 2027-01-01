import P196.Actual196NineTenNineNineFourTenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196NineTenNineNineFourTenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,10,9,9,4,10,0]) : False := by
  exact @Actual196NineTenNineNineFourTenZeroObstruction.actual_nine_ten_nine_nine_four_ten_zero_impossible t L d hL hd hp

#check @Actual196NineTenNineNineFourTenZeroObstruction.actual_nine_ten_nine_nine_four_ten_zero_impossible
#print axioms Actual196NineTenNineNineFourTenZeroObstruction.actual_nine_ten_nine_nine_four_ten_zero_impossible

#check @Actual196NineTenNineNineFourTenZeroObstruction.actual_nine_ten_nine_nine_four_ten_zero_impossible
