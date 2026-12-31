import P196.Actual196OneNineEightSmallFifthObstructions

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,4]) : False := by
  exact Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_four_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,7,6])
    (hr : DecimalDigits.carry (columnSum d L) (L-5)=0) : False := by
  exact Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_six_reverse_zero_impossible t L d hL hd hp hr

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,9,8,8,7])
    (hr : DecimalDigits.carry (columnSum d L) (L-5)=0) : False := by
  exact Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_seven_reverse_zero_impossible t L d hL hd hp hr

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,9,8,8,8,11]) : False := by
  exact Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_eight_eleven_impossible t L d hL hd hp

#print Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_four_impossible
#print axioms Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_four_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_four_impossible
#print Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_six_reverse_zero_impossible
#print axioms Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_six_reverse_zero_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_six_reverse_zero_impossible
#print Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_seven_reverse_zero_impossible
#print axioms Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_seven_reverse_zero_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_seven_reverse_zero_impossible
#print Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_eight_eleven_impossible
#print axioms Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_eight_eleven_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_eight_eleven_impossible

#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_four_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_seven_six_reverse_zero_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_seven_reverse_zero_impossible
#check @Actual196OneNineEightSmallFifthObstructions.actual_one_nine_eight_eight_eight_eleven_impossible
