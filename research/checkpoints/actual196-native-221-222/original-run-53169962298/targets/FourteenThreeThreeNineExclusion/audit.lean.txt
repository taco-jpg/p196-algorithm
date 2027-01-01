import P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice (growing_prefix_frame)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[3,10,15,6]) : False :=
  actual_three_ten_fifteen_six_impossible t W d room can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion.actual_three_ten_fifteen_six_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[7,1,11,14]) : False :=
  actual_seven_one_eleven_fourteen_impossible t W d room can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion.actual_seven_one_eleven_fourteen_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[14,3,3,9]) : False :=
  actual_fourteen_three_three_nine_impossible t W d room can word
#print axioms P196.Actual196NongrowthAdjacency.FourteenThreeThreeNineExclusion.actual_fourteen_three_three_nine_impossible
