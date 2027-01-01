import P196.Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[8,8,8,16,9,18]) : False := by
  exact actual_eight_eight_eight_sixteen_nine_eighteen_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[16,16,17,13,0,18]) : False := by
  exact actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible t L d hL hd hp

#print axioms Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_eight_eight_eight_sixteen_nine_eighteen_impossible
#print axioms Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible

#check @Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_eight_eight_eight_sixteen_nine_eighteen_impossible
#check @Actual196SixteenSixteenSeventeenThirteenZeroEighteenObstruction.actual_sixteen_sixteen_seventeen_thirteen_zero_eighteen_impossible
