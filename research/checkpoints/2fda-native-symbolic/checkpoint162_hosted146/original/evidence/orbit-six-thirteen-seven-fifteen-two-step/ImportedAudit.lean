import P196.Actual196SixThirteenSevenFifteenTwoStep

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196SixThirteenSevenFifteenTwoStep

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenSevenFifteenTwoStep.actual_six_thirteen_seven_fifteen_two_step
example
    (t L : Nat) (d : Nat → Nat) (hL : 9≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[6,13,9,7,7,15]) :
    SevenFifteenTwoStepActualHistory t L d :=
  Actual196SixThirteenSevenFifteenTwoStep.actual_six_thirteen_seven_fifteen_two_step
    t L d hL hd hp
#print axioms Actual196SixThirteenSevenFifteenTwoStep.actual_six_thirteen_seven_fifteen_two_step

#check @Actual196SixThirteenSevenFifteenTwoStep.actual_six_thirteen_seven_fifteen_two_step
