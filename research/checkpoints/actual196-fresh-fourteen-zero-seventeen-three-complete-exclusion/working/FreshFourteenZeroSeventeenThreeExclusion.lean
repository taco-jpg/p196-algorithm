import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory
import P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound
import P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion

/-! SOURCE_ONLY_UNCOMPILED. The SAME actual upstream and explicitly supplied
outgoing return exclude source fifth three after fourth seventeen. -/
namespace P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion

open DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSmallFourthPorts
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeForcedOneHistory
open P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeOneSeventhBound
open P196.Actual196NongrowthAdjacency.SourceNineSeventeenThreeOneZeroSmallSeventhExclusion

set_option autoImplicit false
set_option Elab.async false

theorem supplied_zero_seventeen_three_impossible
    (b s r W L : Nat) (Q B : Nat → Nat)
    (ports : FreshFourteenSmallFourthPortsData b s r W)
    (rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B)
    (event : ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q 2)
    (zero : ActualColumns b 3=0)
    (seventeen : ActualColumns r 3=17)
    (three : ActualColumns r 4=3) : False := by
  have forced := supplied_zero_seventeen_three_forced_one_history
    b s r W L Q B ports rows event zero seventeen three
  have one : ActualColumns r 5=1 := forced.2.2.1
  have zeroSix : ActualColumns r 6=0 := forced.2.2.2
  have upstream := supplied_zero_seventeen_three_one_seventh_le_three
    b s r W ports zero seventeen three one
  obtain ⟨_atTen,_sourceHigh,_sourceLowFour,_middleFourth,
    _middleLowFour,_middleHigh,_currentFourth,_vThird,_terminalThird,
    zeroPorts,_one,_two,_three,_four⟩ := ports.2 (by omega)
  obtain ⟨_uThird,_vThirdZero,_xThird,_xHigh,_yThird,_yHigh,
    nine,_rFourth⟩ := zeroPorts zero
  exact supplied_source_nine_seventeen_three_one_zero_small_seventh_impossible
    (ActualWidth r) W L
    (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2)) Q B
    rows event nine seventeen three one zeroSix upstream.2

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion.supplied_zero_seventeen_three_impossible

end P196.Actual196NongrowthAdjacency.FreshFourteenZeroSeventeenThreeExclusion
