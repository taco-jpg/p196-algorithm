import P196.Direct196Overflow.BThreeThreeFiveObstruction
namespace Direct196Overflow.BThreeThreeFiveObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_two prefix_three prefix_four image_four actual_width_four_positive
   short_forward_nongrowing growing_four_frame growing_equal_balance actual_one_large_impossible)
open Actual196FourteenSourceEighteenZeroReturn
  (overflow_uncons actual_nongrowing_four_relation mode_small_zero_four mode_twelve_four overflow_three_view)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,2,8]) : False :=
  actual_three_two_eight_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,4,17]) : False :=
  actual_six_four_seventeen_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,3,5]) : False :=
  actual_three_three_five_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,6,11]) : False :=
  actual_six_six_eleven_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,13,3]) : False :=
  actual_twelve_thirteen_three_impossible t n d can head

#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_three_two_eight_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_six_four_seventeen_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_three_three_five_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_six_six_eleven_impossible
#print axioms Direct196Overflow.BThreeThreeFiveObstruction.actual_twelve_thirteen_three_impossible
end Direct196Overflow.BThreeThreeFiveObstruction
