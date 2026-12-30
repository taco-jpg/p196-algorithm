import P196.UniformCapLeftTailDynamics.RootEightB537OriginalP13LateFourSixFourTen
import P196.UniformCapLeftTailDynamics.RootEightB537CFourNinePositivePorts

/-! Exclude the complete original P13 source4/5/9 family with the
SAME original Q/B/n, all twenty-one retained records, and the literal
D++[4,10] terminal state. No caller port or prefix is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroOriginalTransport B537RawTwentySixThirdCorrelatedPairs
open B537PhaseTwoThreeFourFiveExclusion
open B537RawTwentySixSevenSevenPhaseTwoTenEarlier
open B537RawTwentySixSecondOpeningCoupledSameWord
open B537OriginalRawTwentySixSevenSevenNext B537OriginalSecondOpeningTenHeads
open B537OriginalSecondOpeningTenFourFixedNine B537OriginalSevenSevenFourTail
open B537OriginalSecondOpeningTenFourNoFourteen
open B537OriginalSevenSevenZeroNine B537ThirteenZeroNineHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537OriginalSecondOpeningThirteenZeroNine B537ThirteenFollowingPhaseTwo
open B537OriginalSecondOpeningThirteenFollowingPhaseTwo B537ClosingFixedNineThirteen
open B537OriginalSecondOpeningThirteenClosing
open B537ThirteenTenReflectedZero B537ThirteenTenFiveEight
open B537OriginalSecondOpeningThirteenTen B537ThirteenTenCoupledExclusion
open B537OriginalSecondOpeningThirteenNoTen B537ClosingFiveZeroTerminal
open B537OriginalSecondOpeningThirteenFive B537ThirteenFourFollowing
open B537OriginalSecondOpeningThirteenFour
open B537LateZeroCorrelation B537OriginalSixHeadLateZero
open B537OriginalSixHeadLateClosing B537OriginalSixHeadFeedback
open B537CFourNinePhaseNineteen B537LateFourSixFourTen
open B537OriginalP13LateFourSixFourTen B537CFourNinePositivePorts
namespace B537OriginalP13Exclusion

theorem closing_b537_original_p13_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7])
    (hPort : exitCarry ((Q 9).drop 11).reverse 1=0) : False := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
      hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,
      hClosingOld,hTen,hNoTen,hFive,hFour,hLate⟩ :=
    closing_b537_original_p13_late_four_six_four_ten
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  obtain ⟨U,A,D,hQ9,hQ11,hQ13,hU,hUImage,hUr,hUState,hUImagePort,hUMap,
      hA,hAImage,hAr,hAMarked,hAMap,hD,hDr,hDState⟩ := hZeroNine
  obtain ⟨A0,B0,C0,D0,F0,hR4,hT6,hP4,hX10,hY7,
      hA0,hB0,hC0,hD0,hF0,hA0Image,hB0Image,hC0Image,hD0Image,
      hA0Reverse,hA0ImageReverse,hB0Reverse,hC0Reverse,
      h20Tail,h22Tail,h24Tail,h26Tail,hB0State,hC0State,hD0State,hF0State⟩ :=
    hLate.four_maps
  have hImage14 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0) := by
    simpa only [hQ13] using hZero.phase14_image_bounded
  have h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0)
      0 0 0 8=B.drop 9++[16] := by
    simpa only [hQ13] using hZero.phase14_complete
  have h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1)
      1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ((Q 17).drop 9) 0 1).reverse 0)
      2=(4::A0)++[4] := by
    simpa only [hR4] using hLate.six_head.phase18
  exact b537_c_four_nine_positive_phase19_tail_impossible
    D (B.drop 9) ((Q 17).drop 9) A0
    hD hZero.b_bounded hLate.six_head.q17_tail_bounded hA0
    hImage14 hZero.phase16_image_bounded hLate.six_head.q17_image_bounded hA0Image
    hDr hDState hA0Reverse hA0ImageReverse h14 hZero.phase16_complete h18

#print axioms closing_b537_original_p13_impossible
end B537OriginalP13Exclusion
end UniformCapLeftTailDynamics
