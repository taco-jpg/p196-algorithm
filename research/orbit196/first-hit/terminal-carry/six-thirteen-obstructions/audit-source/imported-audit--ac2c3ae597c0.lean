import P196.Actual196SixThirteenSevenFifteenZeroObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixThirteenSevenFifteenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenSevenFifteenZeroObstruction.actual_six_thirteen_seven_fifteen_zero_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 9≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[6,13,9,7,7,15,0]) :
    False :=
  Actual196SixThirteenSevenFifteenZeroObstruction.actual_six_thirteen_seven_fifteen_zero_impossible t L d hL hd hp
#print axioms Actual196SixThirteenSevenFifteenZeroObstruction.actual_six_thirteen_seven_fifteen_zero_impossible

#check @Actual196SixThirteenSevenFifteenZeroObstruction.actual_six_thirteen_seven_fifteen_zero_impossible
