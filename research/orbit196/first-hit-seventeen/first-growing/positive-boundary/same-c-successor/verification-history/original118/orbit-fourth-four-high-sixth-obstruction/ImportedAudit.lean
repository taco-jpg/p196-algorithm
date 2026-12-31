import P196.Actual196FourSixteenFourteenLowFourthHighSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196FourSixteenFourteenLowFourthHighSixth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,4,3,11]) : False :=
  @Actual196FourSixteenFourteenLowFourthHighSixth.actual_one_four_three_eleven_impossible t L d hL hd hp

#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_one_four_three_eleven_impossible
#print axioms Actual196FourSixteenFourteenLowFourthHighSixth.actual_one_four_three_eleven_impossible

example (t L F : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hF : 13≤F)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,2,3,F]) : False :=
  @Actual196FourSixteenFourteenLowFourthHighSixth.actual_two_eight_seven_two_three_large_sixth_impossible t L F d hL hF hd hp

#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_two_eight_seven_two_three_large_sixth_impossible
#print axioms Actual196FourSixteenFourteenLowFourthHighSixth.actual_two_eight_seven_two_three_large_sixth_impossible

example (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,7+v]) : False :=
  @Actual196FourSixteenFourteenLowFourthHighSixth.actual_four_sixteen_fourteen_four_seven_high_sixth_impossible t L v d hL hv hd hp

#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_four_sixteen_fourteen_four_seven_high_sixth_impossible
#print axioms Actual196FourSixteenFourteenLowFourthHighSixth.actual_four_sixteen_fourteen_four_seven_high_sixth_impossible

#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_one_four_three_eleven_impossible
#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_two_eight_seven_two_three_large_sixth_impossible
#check @Actual196FourSixteenFourteenLowFourthHighSixth.actual_four_sixteen_fourteen_four_seven_high_sixth_impossible
