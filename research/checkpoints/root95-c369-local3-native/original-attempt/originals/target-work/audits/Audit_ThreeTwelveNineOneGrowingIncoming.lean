import P196.Direct196Nongrowth.ThreeTwelveNineOneGrowingIncoming

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
  P196.Prefix10171.Branch1279Transport
  FourteenEightEighteenNineTwoOlderIncoming
  ThreeTwelveNineOneGrowingIncoming

set_option autoImplicit false
set_option Elab.async false

example (q p : Nat → Nat) (L K : Nat)
    (ha : Admissible K p) (edge : PhysicalStep p q K L)
    (width : 5 ≤ L) (front : wordPrefix q 4 = [3,12,9,1])
    (growing : carry p K = 1) :
    ThreeTwelveNineOneGrowingData q p L K :=
  physical_three_twelve_nine_one_growing q p L K ha edge width front growing

example (t L : Nat) (d : Nat → Nat) (width : 5 ≤ L)
    (can : Canonical (orbit 196 t) d L)
    (front : wordPrefix (columnSum d L) 4 = [3,12,9,1]) :
    ActualThreeTwelveNineOneGrowingData t L d :=
  actual_three_twelve_nine_one_growing t L d width can front

example (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEightEighteenNineTwoOlderData t L d) :
    ActualFourteenEightEighteenNineTwoOlderData t L d ∧
      ActualFourteenEightEighteenNineThreeOlderData t L d :=
  supplied_fourteen_eight_eighteen_nine_three_older t L d data

#print axioms ThreeTwelveNineOneGrowingIncoming.physical_three_twelve_nine_one_growing
#print axioms ThreeTwelveNineOneGrowingIncoming.actual_three_twelve_nine_one_growing
#print axioms ThreeTwelveNineOneGrowingIncoming.supplied_fourteen_eight_eighteen_nine_three_older
