import P196.Direct196Overflow.BTenFifteenZeroFourth
namespace Direct196Overflow.BTenFifteenZeroFourth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (prefix_three prefix_four short_forward_nongrowing actual_width_four_positive)
open Actual196FourteenSourceEighteenZeroReturn (actual_nongrowing_four_relation)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (overflow_uncons growing_source_balance growing_output_bounds)
open Actual196TwoFourteenOuterAncestry
  (actual_two_thirteen_even_large_impossible ten_fifteen_growing_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[5,7,10]) :
    7≤columnSum d n 3 :=
  actual_five_seven_ten_fourth_lower t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[10,15,0]) :
    columnSum d n 3=9 ∨ 15≤columnSum d n 3 :=
  actual_ten_fifteen_zero_fourth_profile t n d can head

example
    (t n c : Nat) (d : Nat → Nat) (cbit : c<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,15,0,3+9*c]) : False :=
  actual_ten_fifteen_zero_three_family_impossible t n c d cbit can head

#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_five_seven_ten_fourth_lower
#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_fourth_profile
#print axioms Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible
end Direct196Overflow.BTenFifteenZeroFourth
