import P196.CapActualNineTenNineNineFourNineTenPredecessorHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open CapActualNineTenNineNineFourNineTenPredecessorHistory

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,10,9,9,4,9,10]) :
    NineTenNineNineFourNineTenPredecessorHistory t L d := by
  exact @CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor t L d hL hd hp

#print CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor
#print axioms CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor

#check @CapActualNineTenNineNineFourNineTenPredecessorHistory.actual_nine_ten_nine_nine_four_nine_ten_predecessor
