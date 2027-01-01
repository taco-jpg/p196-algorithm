import P196.Actual196HeadEighteenZeroZeroFourteenObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroFourteenObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenZeroZeroFourteenObstruction.actual_eighteen_three_seven_fourteen_small_tail_impossible
example
    (t L v w : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hw : w<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,3,7,14,1+9*v,1+9*w]) :
    False :=
  Actual196HeadEighteenZeroZeroFourteenObstruction.actual_eighteen_three_seven_fourteen_small_tail_impossible t L v w d hL hv hw hd hp
#print axioms Actual196HeadEighteenZeroZeroFourteenObstruction.actual_eighteen_three_seven_fourteen_small_tail_impossible

#check @Actual196HeadEighteenZeroZeroFourteenObstruction.refine_actual_head_eighteen_zero_zero_third_bit
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 → z=0) :=
  Actual196HeadEighteenZeroZeroFourteenObstruction.refine_actual_head_eighteen_zero_zero_third_bit t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenZeroZeroFourteenObstruction.refine_actual_head_eighteen_zero_zero_third_bit

#check @Actual196HeadEighteenZeroZeroFourteenObstruction.actual_eighteen_three_seven_fourteen_small_tail_impossible
#check @Actual196HeadEighteenZeroZeroFourteenObstruction.refine_actual_head_eighteen_zero_zero_third_bit
