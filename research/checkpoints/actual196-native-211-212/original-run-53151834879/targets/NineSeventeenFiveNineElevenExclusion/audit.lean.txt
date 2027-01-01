import P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TwoFourteenOuterOneZero (nine_low_one_high_zero_sources)
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open P196.Actual196NongrowthAdjacency.OneFourThirteenSmallFourthExclusion
open P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
open P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t L : Nat) (d : Nat → Nat) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[9,17,5,9,11]) : False := by
  exact P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion.actual_nine_seventeen_five_nine_eleven_impossible t L d room can word
#print axioms P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion.actual_nine_seventeen_five_nine_eleven_impossible
