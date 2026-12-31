import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroIncomingBounds
set_option autoImplicit false

example
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : 9≤U) (hU17 : U≤17)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,10,17,U]) :
    U≤columnSum d L 4+9 ∧ columnSum d L 4≤U+2 :=
  actual_one_ten_seventeen_fifth_bounds t L U d hL hU hU17 can word

#print axioms actual_one_ten_seventeen_fifth_bounds

