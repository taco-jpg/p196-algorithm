import P196.Actual196NineNineElevenEighteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,9,11,18]) : False :=
  Actual196NineNineElevenEighteenObstruction.actual_nine_nine_eleven_eighteen_impossible
    t L d hL hd hp

#print axioms Actual196NineNineElevenEighteenObstruction.actual_nine_nine_eleven_eighteen_impossible

#check @Actual196NineNineElevenEighteenObstruction.actual_nine_nine_eleven_eighteen_impossible
