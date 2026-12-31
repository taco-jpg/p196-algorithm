import P196.Actual196SixThirteenEightTwelveSmallSeventhObstruction
open Lychrel196 DecimalDigits SevenColumnProjection
open Actual196SixThirteenEightTwelveSmallSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_three_six_thirteen_fifteen_small_seventh_impossible
example
    (t L C : Nat) (digits : Nat → Nat) (hL : 9≤L) (hC : C≤12)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 7=[3,6,9,13,13,15,C]) : False :=
  Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_three_six_thirteen_fifteen_small_seventh_impossible
    t L C digits hL hC hd hp
#print axioms Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_three_six_thirteen_fifteen_small_seventh_impossible

#check @Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_six_thirteen_eight_twelve_small_seventh_impossible
example
    (t L v : Nat) (digits : Nat → Nat) (hL : 9≤L) (hv : v≤5)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 7=[6,13,9,7,8,12,v]) : False :=
  Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_six_thirteen_eight_twelve_small_seventh_impossible
    t L v digits hL hv hd hp
#print axioms Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_six_thirteen_eight_twelve_small_seventh_impossible

#check @Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_three_six_thirteen_fifteen_small_seventh_impossible
#check @Actual196SixThirteenEightTwelveSmallSeventhObstruction.actual_six_thirteen_eight_twelve_small_seventh_impossible
