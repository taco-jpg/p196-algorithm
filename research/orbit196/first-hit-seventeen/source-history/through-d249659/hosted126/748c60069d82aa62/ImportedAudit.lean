import P196.Actual196ElevenSixOneThreeObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196ElevenSixOneThreeObstruction

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[1,9,7,5]) : False :=
  Actual196ElevenSixOneThreeObstruction.actual_one_nine_seven_five_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,17,10,1]) : False :=
  Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_ten_one_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,17,14,11]) : False :=
  Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_fourteen_eleven_impossible t L d hL hd hp

example
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[11,6+9*a,1+9*b,3]) : False :=
  Actual196ElevenSixOneThreeObstruction.actual_eleven_six_one_three_impossible t L a b d hL ha hb hd hp

#check @Actual196ElevenSixOneThreeObstruction.actual_one_nine_seven_five_impossible
#print axioms Actual196ElevenSixOneThreeObstruction.actual_one_nine_seven_five_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_ten_one_impossible
#print axioms Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_ten_one_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_fourteen_eleven_impossible
#print axioms Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_fourteen_eleven_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_eleven_six_one_three_impossible
#print axioms Actual196ElevenSixOneThreeObstruction.actual_eleven_six_one_three_impossible

#check @Actual196ElevenSixOneThreeObstruction.actual_one_nine_seven_five_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_ten_one_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_five_seventeen_fourteen_eleven_impossible
#check @Actual196ElevenSixOneThreeObstruction.actual_eleven_six_one_three_impossible
