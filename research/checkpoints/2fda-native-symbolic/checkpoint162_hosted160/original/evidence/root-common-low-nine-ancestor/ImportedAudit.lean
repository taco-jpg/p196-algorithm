import P196.Actual196CommonLowNineAncestorObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196CommonLowNinePredecessorObstruction

open Actual196CommonLowNineAncestorObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196CommonLowNineAncestorObstruction.actual_ten_bit_eleven_bit_sixteen_impossible
example
    (t L a c : Nat) (d : Nat → Nat)
    (hL : 6≤L) (ha : a<2) (hc : c<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,7+9*a,11,7+9*c,16,9]) : False := by
  exact @Actual196CommonLowNineAncestorObstruction.actual_ten_bit_eleven_bit_sixteen_impossible t L a c d hL ha hc hd hp
#print axioms Actual196CommonLowNineAncestorObstruction.actual_ten_bit_eleven_bit_sixteen_impossible

#check @Actual196CommonLowNineAncestorObstruction.actual_one_eight_nine_nine_fourteen_six_impossible
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,8,9,9,14,6]) : False := by
  exact @Actual196CommonLowNineAncestorObstruction.actual_one_eight_nine_nine_fourteen_six_impossible t L d hL hd hp
#print axioms Actual196CommonLowNineAncestorObstruction.actual_one_eight_nine_nine_fourteen_six_impossible


#check @Actual196CommonLowNineAncestorObstruction.actual_ten_bit_eleven_bit_sixteen_impossible
#check @Actual196CommonLowNineAncestorObstruction.actual_one_eight_nine_nine_fourteen_six_impossible
