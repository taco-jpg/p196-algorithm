import P196.CapI18LowOneEighteenThreeSevenAncestor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open CapI18LowOneEighteenThreeSevenAncestor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [18,3,7,5,1,9]) : False :=
  CapI18LowOneEighteenThreeSevenAncestor.actual_eighteen_three_seven_five_one_nine_impossible
    t L d hL hd hp

#check @CapI18LowOneEighteenThreeSevenAncestor.actual_eighteen_three_seven_five_one_nine_impossible
#print axioms CapI18LowOneEighteenThreeSevenAncestor.actual_eighteen_three_seven_five_one_nine_impossible

#check @CapI18LowOneEighteenThreeSevenAncestor.actual_eighteen_three_seven_five_one_nine_impossible
