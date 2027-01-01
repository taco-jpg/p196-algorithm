import P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound


open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound
example
    (j C : Nat) (jBit : j<2) (s : List Nat)
    (history : OverflowTail [4,13,j,C] s 10 1 1) : C≤10+j :=
  P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound.one_four_thirteen_fifth_bound j C jBit s history

#print axioms P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound.one_four_thirteen_fifth_bound

example
    (t L j C : Nat) (d : Nat → Nat) (jBit : j<2) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,4,13,j,C]) : C≤10+j :=
  P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound.actual_one_four_thirteen_fifth_bound t L j C d jBit room can word

#print axioms P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound.actual_one_four_thirteen_fifth_bound

