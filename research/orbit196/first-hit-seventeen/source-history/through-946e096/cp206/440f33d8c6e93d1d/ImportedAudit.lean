import P196.Actual196FiveThirteenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FiveThirteenZeroObstruction

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[1,8,4]) : False :=
  Actual196FiveThirteenZeroObstruction.actual_one_eight_four_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[2,16,9]) : False :=
  Actual196FiveThirteenZeroObstruction.actual_two_sixteen_nine_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 4≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[5,13,0]) : False :=
  Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible t L d hL hd hp

#check @Actual196FiveThirteenZeroObstruction.actual_one_eight_four_impossible
#print axioms Actual196FiveThirteenZeroObstruction.actual_one_eight_four_impossible
#check @Actual196FiveThirteenZeroObstruction.actual_two_sixteen_nine_impossible
#print axioms Actual196FiveThirteenZeroObstruction.actual_two_sixteen_nine_impossible
#check @Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible
#print axioms Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible

#check @Actual196FiveThirteenZeroObstruction.actual_one_eight_four_impossible
#check @Actual196FiveThirteenZeroObstruction.actual_two_sixteen_nine_impossible
#check @Actual196FiveThirteenZeroObstruction.actual_five_thirteen_zero_impossible
