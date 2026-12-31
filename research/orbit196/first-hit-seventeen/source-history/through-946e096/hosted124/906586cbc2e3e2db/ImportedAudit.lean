import P196.Actual196OneNineEightSevenFifthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L B : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[5,8,10,7,B]) : B≤10 :=
  Actual196OneNineEightSevenFifthObstruction.actual_five_eight_ten_seven_fifth_bound t L B d hL hd hp

example
    (t L A : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hA : 2≤A) (hA9 : A≠9)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[10,17,0,16,A]) : False :=
  Actual196OneNineEightSevenFifthObstruction.actual_ten_seventeen_zero_sixteen_fifth_impossible t L A d hL hA hA9 hd hp

example
    (t L w : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hw : w<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,9+5*w]) : False :=
  Actual196OneNineEightSevenFifthObstruction.actual_one_nine_eight_seven_nine_fourteen_impossible t L w d hL hw hd hp

#check Actual196OneNineEightSevenFifthObstruction.actual_five_eight_ten_seven_fifth_bound
#print axioms Actual196OneNineEightSevenFifthObstruction.actual_five_eight_ten_seven_fifth_bound
#check Actual196OneNineEightSevenFifthObstruction.actual_ten_seventeen_zero_sixteen_fifth_impossible
#print axioms Actual196OneNineEightSevenFifthObstruction.actual_ten_seventeen_zero_sixteen_fifth_impossible
#check Actual196OneNineEightSevenFifthObstruction.actual_one_nine_eight_seven_nine_fourteen_impossible
#print axioms Actual196OneNineEightSevenFifthObstruction.actual_one_nine_eight_seven_nine_fourteen_impossible

#check @Actual196OneNineEightSevenFifthObstruction.actual_five_eight_ten_seven_fifth_bound
#check @Actual196OneNineEightSevenFifthObstruction.actual_ten_seventeen_zero_sixteen_fifth_impossible
#check @Actual196OneNineEightSevenFifthObstruction.actual_one_nine_eight_seven_nine_fourteen_impossible
