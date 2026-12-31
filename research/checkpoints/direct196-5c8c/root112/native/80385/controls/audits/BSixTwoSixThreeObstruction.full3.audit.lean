import P196.Direct196Overflow.BSixTwoSixThreeObstruction
namespace Direct196Overflow.BSixTwoSixThreeObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_four image_four actual_width_four_positive growing_four_frame)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,10,11,0]) : False :=
  actual_one_ten_eleven_zero_impossible t n d room can head

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,1,3,1]) : False :=
  actual_three_one_three_one_impossible t n d room can head

example
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[6,2,6,3]) : False :=
  actual_six_two_six_three_impossible t n d room can head

#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_one_ten_eleven_zero_impossible
#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_three_one_three_one_impossible
#print axioms Direct196Overflow.BSixTwoSixThreeObstruction.actual_six_two_six_three_impossible
end Direct196Overflow.BSixTwoSixThreeObstruction
