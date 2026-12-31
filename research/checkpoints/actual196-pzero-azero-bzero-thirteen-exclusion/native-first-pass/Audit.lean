import P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroPrehistory
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.PZeroAZeroBZeroThirteenExclusion
set_option autoImplicit false

example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[1,10,17,10]) :
    columnSum d L 4≤12 :=
  actual_one_ten_seventeen_ten_fifth_upper t L d hL can word

#print axioms actual_one_ten_seventeen_ten_fifth_upper

example
    (t L : Nat) (d : Nat → Nat) (hL : 4≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,7,4,13]) : False :=
  actual_twelve_seven_four_thirteen_impossible t L d hL can word

#print axioms actual_twelve_seven_four_thirteen_impossible

example
    (t L J7 n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 0 1 0 0 1 n7 e7) : False :=
  pzero_azero_bzero_z0_r1_c1_impossible t L J7 n7 e7 source

#print axioms pzero_azero_bzero_z0_r1_c1_impossible

