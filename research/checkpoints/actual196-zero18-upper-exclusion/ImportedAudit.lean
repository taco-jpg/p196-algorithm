import P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

example
    (k W v : Nat) (d : Nat → Nat) (hW : 6 ≤ W) (hv : 10 ≤ v)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [5,13,15,v]) : False :=
  P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_five_thirteen_fifteen_upper_impossible k W v d hW hv hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_five_thirteen_fifteen_upper_impossible

example
    (k W : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [11,7,12]) :
    columnSum d W 3=0 :=
  P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero

