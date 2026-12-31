import P196.Actual196OneNineEightSevenLargeFifthObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196OneNineEightSevenLargeFifthObstruction

example
    (t L B : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hB2 : 2≤B) (hB8 : B≤8) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,7+B]) : False :=
  Actual196OneNineEightSevenLargeFifthObstruction.actual_one_nine_eight_seven_large_fifth_impossible t L B d hL hB2 hB8 hd hp

#check @Actual196OneNineEightSevenLargeFifthObstruction.actual_one_nine_eight_seven_large_fifth_impossible
#print axioms Actual196OneNineEightSevenLargeFifthObstruction.actual_one_nine_eight_seven_large_fifth_impossible

#check @Actual196OneNineEightSevenLargeFifthObstruction.actual_one_nine_eight_seven_large_fifth_impossible
