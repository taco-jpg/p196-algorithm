import P196.Direct196Overflow.BOneFiveTenFourthLowerBound
namespace Direct196Overflow.BOneFiveTenFourthLowerBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[1,5,10]) :
    5≤columnSum d n 3 :=
  _root_.Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,5,10,4]) : False :=
  _root_.Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible t n d can head

end Direct196Overflow.BOneFiveTenFourthLowerBound

#print axioms Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_fourth_ge_five
#print axioms Direct196Overflow.BOneFiveTenFourthLowerBound.actual_one_five_ten_four_impossible
