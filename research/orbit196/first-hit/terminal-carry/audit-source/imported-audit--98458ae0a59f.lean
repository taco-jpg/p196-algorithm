import P196.Actual196HeadEighteenZeroZeroLastOneObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroLastOneObstruction
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_four_ten_sixteen_five_twelve_small_sixth_impossible
example
    (t L B : Nat) (d : Nat → Nat) (hL : 7≤L) (hB : B≤4)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,10,16,5,12,B]) : False :=
  Actual196HeadEighteenZeroZeroLastOneObstruction.actual_four_ten_sixteen_five_twelve_small_sixth_impossible t L B d hL hB hd hp
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_four_ten_sixteen_five_twelve_small_sixth_impossible

#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_eighteen_three_seven_five_ten_one_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[18,3,7,5,10,1]) : False :=
  Actual196HeadEighteenZeroZeroLastOneObstruction.actual_eighteen_three_seven_five_ten_one_impossible t L d hL hd hp
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_eighteen_three_seven_five_ten_one_impossible

#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_head_eighteen_zero_zero_last_one_impossible
example
    (t L z v : Nat) (digits : Nat → Nat)
    (hL : 6≤L) (hz : z<2) (hv : v<2)
    (hd : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=[18,3,7,5+9*z,1+9*v,1]) :
    False :=
  Actual196HeadEighteenZeroZeroLastOneObstruction.actual_head_eighteen_zero_zero_last_one_impossible t L z v digits hL hz hv hd hp
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.actual_head_eighteen_zero_zero_last_one_impossible

#check @Actual196HeadEighteenZeroZeroLastOneObstruction.refine_actual_head_eighteen_zero_zero_last_bit
example
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 → z=0 ∧ w=1) :=
  Actual196HeadEighteenZeroZeroLastOneObstruction.refine_actual_head_eighteen_zero_zero_last_bit t R K c d x y z v w n r q hr old
#print axioms Actual196HeadEighteenZeroZeroLastOneObstruction.refine_actual_head_eighteen_zero_zero_last_bit

#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_four_ten_sixteen_five_twelve_small_sixth_impossible
#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_eighteen_three_seven_five_ten_one_impossible
#check @Actual196HeadEighteenZeroZeroLastOneObstruction.actual_head_eighteen_zero_zero_last_one_impossible
#check @Actual196HeadEighteenZeroZeroLastOneObstruction.refine_actual_head_eighteen_zero_zero_last_bit
