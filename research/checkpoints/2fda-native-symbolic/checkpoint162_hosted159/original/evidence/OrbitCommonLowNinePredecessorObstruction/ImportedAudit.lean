import P196.Actual196CommonLowNinePredecessorObstruction

open Lychrel196 DecimalDigits SevenColumnProjection
open Actual196CommonLowNinePredecessorObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196CommonLowNinePredecessorObstruction.actual_five_three_fifteen_impossible
example (t L U : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,3,15,U]) : False :=
  actual_five_three_fifteen_impossible t L U d hL hd hp

#print axioms Actual196CommonLowNinePredecessorObstruction.actual_five_three_fifteen_impossible

#check @Actual196CommonLowNinePredecessorObstruction.actual_five_eight_five_high_impossible
example (t L U : Nat) (d : Nat → Nat) (hL : 6≤L) (hU : 13≤U)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[5,8,5,U]) : False :=
  actual_five_eight_five_high_impossible t L U d hL hU hd hp

#print axioms Actual196CommonLowNinePredecessorObstruction.actual_five_eight_five_high_impossible

#check @Actual196CommonLowNinePredecessorObstruction.actual_five_three_fifteen_impossible
#check @Actual196CommonLowNinePredecessorObstruction.actual_five_eight_five_high_impossible
