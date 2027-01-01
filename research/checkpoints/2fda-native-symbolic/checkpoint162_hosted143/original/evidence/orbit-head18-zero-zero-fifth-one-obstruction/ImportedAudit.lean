import P196.Actual196HeadEighteenZeroZeroFifthOneObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroFifthOneObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenZeroZeroFifthOneObstruction.actual_eighteen_three_seven_five_one_ten_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,3,7,5,1,10]) : False :=
  Actual196HeadEighteenZeroZeroFifthOneObstruction.actual_eighteen_three_seven_five_one_ten_impossible t L d hL hd hp
#print axioms Actual196HeadEighteenZeroZeroFifthOneObstruction.actual_eighteen_three_seven_five_one_ten_impossible

#check @Actual196HeadEighteenZeroZeroFifthOneObstruction.refine_actual_head_eighteen_zero_zero_fifth_bit
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 → z=0 ∧ v=1 ∧ w=1) :=
  Actual196HeadEighteenZeroZeroFifthOneObstruction.refine_actual_head_eighteen_zero_zero_fifth_bit t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenZeroZeroFifthOneObstruction.refine_actual_head_eighteen_zero_zero_fifth_bit

#check @Actual196HeadEighteenZeroZeroFifthOneObstruction.actual_eighteen_three_seven_five_one_ten_impossible
#check @Actual196HeadEighteenZeroZeroFifthOneObstruction.refine_actual_head_eighteen_zero_zero_fifth_bit
