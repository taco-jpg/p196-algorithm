import P196.Actual196EighteenFourFiveFourObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196EighteenFourFiveFourObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196EighteenFourFiveFourObstruction.actual_eleven_three_twelve_seven_sixteen_fourth_impossible
example (t L a b c : Nat) (d : Nat → Nat)
    (hL : 5≤L) (ha : a<2) (hb : b<2) (hc : c<2) (hcb : c≤b)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,3+9*a,7+9*b,9*c]) : False :=
  Actual196EighteenFourFiveFourObstruction.actual_eleven_three_twelve_seven_sixteen_fourth_impossible
    t L a b c d hL ha hb hc hcb hd hp
#print axioms Actual196EighteenFourFiveFourObstruction.actual_eleven_three_twelve_seven_sixteen_fourth_impossible

#check @Actual196EighteenFourFiveFourObstruction.actual_two_five_ten_seven_impossible
example (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,5,10,7]) : False :=
  Actual196EighteenFourFiveFourObstruction.actual_two_five_ten_seven_impossible t L d hL hd hp
#print axioms Actual196EighteenFourFiveFourObstruction.actual_two_five_ten_seven_impossible

#check @Actual196EighteenFourFiveFourObstruction.actual_eighteen_four_five_four_impossible
example (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[18,4,5,4]) : False :=
  Actual196EighteenFourFiveFourObstruction.actual_eighteen_four_five_four_impossible t L d hL hd hp
#print axioms Actual196EighteenFourFiveFourObstruction.actual_eighteen_four_five_four_impossible

#check @Actual196EighteenFourFiveFourObstruction.actual_eleven_three_twelve_seven_sixteen_fourth_impossible
#check @Actual196EighteenFourFiveFourObstruction.actual_two_five_ten_seven_impossible
#check @Actual196EighteenFourFiveFourObstruction.actual_eighteen_four_five_four_impossible
