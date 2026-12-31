import P196.Actual196SixThirteenFourSevenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Agent124.FastPred
open Actual196SixThirteenFourSevenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L v w : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hv : 14≤v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,6,v,w]) : False :=
  @Actual196SixThirteenFourSevenObstruction.actual_three_six_large_impossible t L v w d hL hv hd hp

#check @Actual196SixThirteenFourSevenObstruction.actual_three_six_large_impossible
#print axioms Actual196SixThirteenFourSevenObstruction.actual_three_six_large_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [3,6,12,3]) : False :=
  @Actual196SixThirteenFourSevenObstruction.actual_three_six_twelve_three_impossible t L d hL hd hp

#check @Actual196SixThirteenFourSevenObstruction.actual_three_six_twelve_three_impossible
#print axioms Actual196SixThirteenFourSevenObstruction.actual_three_six_twelve_three_impossible

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [6,13,4,7]) : False :=
  @Actual196SixThirteenFourSevenObstruction.actual_six_thirteen_four_seven_impossible t L d hL hd hp

#check @Actual196SixThirteenFourSevenObstruction.actual_six_thirteen_four_seven_impossible
#print axioms Actual196SixThirteenFourSevenObstruction.actual_six_thirteen_four_seven_impossible

#check @Actual196SixThirteenFourSevenObstruction.actual_three_six_large_impossible
#check @Actual196SixThirteenFourSevenObstruction.actual_three_six_twelve_three_impossible
#check @Actual196SixThirteenFourSevenObstruction.actual_six_thirteen_four_seven_impossible
