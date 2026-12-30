import P196.Actual196C2BOneHFourteenObstruction

open Lychrel196 DecimalDigits SevenColumnProjection
open Actual196C2BOneHFourteenPredecessor
open Actual196C2BOneHFourteenLowSeventhCertificate
open Actual196C2BOneFixedLowerSevenObstruction
open Actual196C2BOneHFourteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L v : Nat) (d : Nat → Nat)
    (_hL : 7≤L) (_hlo : 9≤v) (_hhi : v≤13)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 7=[9,14,11,5,4,9,v]),
  False :=
  Actual196C2BOneHFourteenObstruction.actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible

#check Actual196C2BOneHFourteenObstruction.actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible
#print axioms Actual196C2BOneHFourteenObstruction.actual_nine_fourteen_eleven_five_four_nine_low_seventh_impossible

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hL : 6≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 6=[10,4,7,7,9,14]),
  False :=
  Actual196C2BOneHFourteenObstruction.actual_ten_four_seven_seven_nine_fourteen_impossible

#check Actual196C2BOneHFourteenObstruction.actual_ten_four_seven_seven_nine_fourteen_impossible
#print axioms Actual196C2BOneHFourteenObstruction.actual_ten_four_seven_seven_nine_fourteen_impossible

