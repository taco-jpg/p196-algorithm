import P196.Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization

#check (@Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_two_two_four_three_nine_impossible :
  ∀ (t : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d 9 →
    wordPrefix (columnSum d 9) 4=[2,2,4,3] → False)
#check (@Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_four_four_eight_seven_nine_impossible :
  ∀ (t : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d 9 →
    wordPrefix (columnSum d 9) 4=[4,4,8,7] → False)
#check (@Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_sixteen_seventeen_thirteen_nine_width_at_least_ten :
  ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n →
    wordPrefix (columnSum d n) 4=[16,17,13,9] → 10≤n)

#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_two_two_four_three_nine_impossible
#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_four_four_eight_seven_nine_impossible
#print axioms Direct196Overflow.BSixteenSeventeenThirteenNineWidthTen.actual_sixteen_seventeen_thirteen_nine_width_at_least_ten
