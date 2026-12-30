import P196.Actual196C2BOneJZeroSeventhFifteenObstruction

open Lychrel196 DecimalDigits SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L : Nat) (d : Nat → Nat), 7 ≤ L →
  Canonical (orbit 196 t) d L →
  wordPrefix (columnSum d L) 7 = [2,8,7,2,3,9,15] → False :=
  Actual196C2BOneJZeroSeventhFifteenObstruction.actual_two_eight_seven_two_three_nine_fifteen_impossible

#check Actual196C2BOneJZeroSeventhFifteenObstruction.actual_two_eight_seven_two_three_nine_fifteen_impossible
#print axioms Actual196C2BOneJZeroSeventhFifteenObstruction.actual_two_eight_seven_two_three_nine_fifteen_impossible
