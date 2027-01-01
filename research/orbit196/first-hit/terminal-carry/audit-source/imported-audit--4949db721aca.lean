import P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[1,1,0,10,4,10,17]) : False := by
  exact @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_one_one_zero_ten_four_ten_seventeen_impossible t L d hL hd hp

example
    (t L W : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hW : W=15 ∨ W=16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[2,2,1,0,10,1,W]) : False := by
  exact @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_two_two_one_zero_ten_one_high_seventh_impossible t L W d hL hW hd hp

#check @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_one_one_zero_ten_four_ten_seventeen_impossible
#check @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_two_two_one_zero_ten_one_high_seventh_impossible
#print axioms Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_one_one_zero_ten_four_ten_seventeen_impossible
#print axioms Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_two_two_one_zero_ten_one_high_seventh_impossible

#check @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_one_one_zero_ten_four_ten_seventeen_impossible
#check @Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_two_two_one_zero_ten_one_high_seventh_impossible
