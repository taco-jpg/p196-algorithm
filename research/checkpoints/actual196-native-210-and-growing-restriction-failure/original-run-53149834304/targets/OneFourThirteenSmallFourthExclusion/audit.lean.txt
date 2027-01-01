import P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (j : Nat) (jBit : j<2) (s : List Nat)
    (history : OverflowTail [4,13,j,11+5*j] s 10 1 1) : False := by
  exact P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion.one_four_thirteen_small_fourth_growing_impossible j jBit s history
#print axioms P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion.one_four_thirteen_small_fourth_growing_impossible

example
    (t L j : Nat) (d : Nat → Nat) (jBit : j<2) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,4,13,j,11+5*j]) : False := by
  exact P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion.actual_one_four_thirteen_small_fourth_impossible t L j d jBit room can word
#print axioms P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion.actual_one_four_thirteen_small_fourth_impossible

