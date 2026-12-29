import P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn

set_option autoImplicit false
set_option Elab.async false

example
    (t n : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d n)
    (hp : wordPrefix (columnSum d n) 4 = [3,4,9,10]) :
    ReturnAtTen t n d := by
  exact P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn.actual196_three_four_nine_ten_selected_return t n d hd hp

#check P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn.actual196_three_four_nine_ten_selected_return
#print P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn.ReturnAtTen
#print axioms P196.Actual196NongrowthAdjacency.ThreeFourNineTenSelectedReturn.actual196_three_four_nine_ten_selected_return
