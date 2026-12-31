import P196.Direct196Overflow.BTenThirteenFiveNineExclusion
namespace Direct196Overflow.BTenThirteenFiveNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,6,12,18]) : False :=
  _root_.Direct196Overflow.BTenThirteenFiveNineExclusion.actual_one_six_twelve_eighteen_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,13,5,17]) : False :=
  _root_.Direct196Overflow.BTenThirteenFiveNineExclusion.actual_two_thirteen_five_seventeen_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[5,6,12,14]) : False :=
  _root_.Direct196Overflow.BTenThirteenFiveNineExclusion.actual_five_six_twelve_fourteen_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[10,13,5,9]) : False :=
  _root_.Direct196Overflow.BTenThirteenFiveNineExclusion.actual_ten_thirteen_five_nine_impossible t n d can head

end Direct196Overflow.BTenThirteenFiveNineExclusion

#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_one_six_twelve_eighteen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_two_thirteen_five_seventeen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_five_six_twelve_fourteen_impossible
#print axioms Direct196Overflow.BTenThirteenFiveNineExclusion.actual_ten_thirteen_five_nine_impossible
