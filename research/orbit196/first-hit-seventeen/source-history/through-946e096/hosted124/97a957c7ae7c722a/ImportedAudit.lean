import P196.Actual196ElevenSixOneHighSixthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FiveSeventeenNineEightEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat)
    (history : FiveSeventeenNineEightEarlierHistory t L d) : False :=
  Actual196ElevenSixOneHighSixthObstruction.five_seventeen_nine_eight_history_impossible t L d history

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) : False :=
  Actual196ElevenSixOneHighSixthObstruction.actual_five_seventeen_nine_eight_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (history : ElevenFifteenTenEarlierHistory t L d) : False :=
  Actual196ElevenSixOneHighSixthObstruction.eleven_fifteen_ten_history_impossible t L d history

example
    (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) : False :=
  Actual196ElevenSixOneHighSixthObstruction.actual_eleven_six_one_high_sixth_impossible t L a b d hL ha hb hd hp

#check Actual196ElevenSixOneHighSixthObstruction.five_seventeen_nine_eight_history_impossible
#print axioms Actual196ElevenSixOneHighSixthObstruction.five_seventeen_nine_eight_history_impossible
#check Actual196ElevenSixOneHighSixthObstruction.actual_five_seventeen_nine_eight_impossible
#print axioms Actual196ElevenSixOneHighSixthObstruction.actual_five_seventeen_nine_eight_impossible
#check Actual196ElevenSixOneHighSixthObstruction.eleven_fifteen_ten_history_impossible
#print axioms Actual196ElevenSixOneHighSixthObstruction.eleven_fifteen_ten_history_impossible
#check Actual196ElevenSixOneHighSixthObstruction.actual_eleven_six_one_high_sixth_impossible
#print axioms Actual196ElevenSixOneHighSixthObstruction.actual_eleven_six_one_high_sixth_impossible

#check @Actual196ElevenSixOneHighSixthObstruction.five_seventeen_nine_eight_history_impossible
#check @Actual196ElevenSixOneHighSixthObstruction.actual_five_seventeen_nine_eight_impossible
#check @Actual196ElevenSixOneHighSixthObstruction.eleven_fifteen_ten_history_impossible
#check @Actual196ElevenSixOneHighSixthObstruction.actual_eleven_six_one_high_sixth_impossible
