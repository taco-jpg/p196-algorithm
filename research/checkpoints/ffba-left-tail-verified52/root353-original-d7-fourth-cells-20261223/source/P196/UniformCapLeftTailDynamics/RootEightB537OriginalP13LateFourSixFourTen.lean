import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondOpeningThirteenFour
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSixHeadFeedback
import P196.UniformCapLeftTailDynamics.RootEightB537CFourNinePhaseNineteen
import P196.UniformCapLeftTailDynamics.RootEightB537LateFourSixFourTen

/-! Attach the phase14/16/18 head4 and complete late four-map
correlation to the SAME original P13 source4/5/9 family.
All twenty earlier records remain, including the source10
exclusion, source4 alternatives and independent source5 data.
No new physical prefix or port guard is introduced.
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
namespace B537OriginalP13LateFourSixFourTen

structure B537P13LateHeadData
    (Q : Nat → List Nat) (B : List Nat) (R29 : List Nat) : Prop where
  late_zero : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25)
  six_head : B537SixHeadLateData Q
  closing : B537FirstLateClosingData Q R29
  feedback : B537SixHeadFeedbackData Q B
  q19_head_four : ((Q 19).drop 9).headD 0=4
  four_maps : B537FourSixFourTenData ((Q 19).drop 9)
    ((Q 21).drop 9) ((Q 23).drop 8) ((Q 25).drop 8) ((Q 27).drop 8)
  q25_following_forward_zero : exitCarry ((Q 25).drop 8).tail 1=0
  q27_following_forward_one : exitCarry ((Q 27).drop 8).tail 0=1
  q25_following_nonempty : ((Q 25).drop 8).tail≠[]
  q27_following_nonempty : ((Q 27).drop 8).tail≠[]

theorem closing_b537_original_p13_late_four_six_four_ten
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7])
    (hPort : exitCarry ((Q 9).drop 11).reverse 1=0) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧ SevenSevenNextWords Q ∧
      PhaseOneSixteenTenEarlierImplication Q ∧
      PhaseOneSixteenTenSecondCoupledData Q ∧ SecondOpeningTenHeadsData Q ∧
      SecondOpeningTenFourFixedNineData Q ∧ ThirdTenthPairData Q ∧
      SevenSevenFourTailData Q ∧ SecondOpeningTenFourNoFourteenData Q ∧
      SevenSevenZeroNineData Q ∧ SecondOpeningThirteenZeroNineData Q ∧
      SecondOpeningThirteenFollowingPhaseTwoData Q ∧
      SecondOpeningThirteenClosingData Q ∧ SecondOpeningThirteenTenData Q ∧
      SecondOpeningThirteenNoTenData Q ∧ SecondOpeningThirteenFiveData Q ∧
      SecondOpeningThirteenFourData Q ∧ B537P13LateHeadData Q B R29 := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
      hFixed,hPairs,hFourTail,hNoFourteen,hZeroNine,hThirteen,hFollowing,
      hClosingOld,hTen,hNoTen,hFive,hFour⟩ :=
    closing_b537_original_second_opening_thirteen_four
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hZeroNineKeep := hZeroNine
  obtain ⟨U,A,D,hQ9,hQ11,hQ13,hU,hUImage,hUr,hUState,hUImagePort,hUMap,
      hA,hAImage,hAr,hAMarked,hAMap,hD,hDr,hDState⟩ := hZeroNine
  have hHead : ((Q 11).drop 10).headD 0=6 := by
    simpa only [hQ11,List.headD_cons]
  obtain ⟨hWholeLate,hEntranceLate,hCoverageLate,hZeroLate,
      hLate,hSix,hClosing,hFeedback⟩ :=
    closing_b537_original_six_head_feedback Q h B n R29
      hWhole h29 hB9 hHead
  have hImage14 : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0) := by
    simpa only [hQ13] using hZero.phase14_image_bounded
  have h14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::9::D) 1 0)
      0 0 0 8=B.drop 9++[16] := by
    simpa only [hQ13] using hZero.phase14_complete
  have hRHead : ((Q 19).drop 9).headD 0=4 :=
    b537_c_four_nine_phase19_head_four D (B.drop 9)
      ((Q 17).drop 9) ((Q 19).drop 9)
      hD hZero.b_bounded hSix.q17_tail_bounded hSix.q19_tail_bounded
      hImage14 hZero.phase16_image_bounded hSix.q17_image_bounded
      hDr h14 hZero.phase16_complete hSix.phase18
  have h20Exact : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ((Q 19).drop 9) 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ((Q 19).drop 9) 0 0).reverse 0)
      8=(Q 21).drop 9++[16] := by
    simpa only [hSix.q19_reverse_zero,Nat.add_zero] using hLate.phase20
  have hFourMaps := b537_late_four_six_four_ten_complete
    ((Q 19).drop 9) ((Q 21).drop 9) ((Q 23).drop 8)
    ((Q 25).drop 8) ((Q 27).drop 8)
    hSix.q19_tail_bounded hLate.a_tail_bounded hLate.p_tail_bounded
    hClosing.phase26.source_bounded hClosing.phase26.target_bounded
    hLate.s_image_bounded hLate.a_image_bounded hLate.p_image_bounded
    hClosing.phase26.image_bounded hRHead hLate.a_tail_reverse
    hClosing.phase26.source_reverse_one hClosing.phase28.source_reverse_zero
    h20Exact hSix.phase22 hSix.phase24 hClosing.phase26.scan
  have hFourMapsKeep := hFourMaps
  obtain ⟨A0,B0,C0,D0,F0,hR4,hT6,hP4,hX10,hY7,hRest⟩ := hFourMaps
  have hD0 : bounded D0 := hRest.2.2.2.1
  have hd0 : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun z hz => hD0 z (List.mem_reverse.mp hz))
  have hDForward : exitCarry D0 1=0 := by
    have hh := hClosing.q25_tail_forward_zero
    rw [hX10] at hh
    change exitCarry D0 1=0 at hh
    exact hh
  have hYDiv : ((7+exitCarry D0.reverse 0)+0)/10=0 := by omega
  have hFForward : exitCarry F0 0=1 := by
    have hh := hClosing.q27_tail_forward_one
    rw [hY7] at hh
    simpa only [exitCarry,hYDiv] using hh
  have hDNe : D0≠[] := by
    intro hn
    have hh := hDForward
    rw [hn] at hh
    change (1 : Nat)=0 at hh
    omega
  have hFNe : F0≠[] := by
    intro hn
    have hh := hFForward
    rw [hn] at hh
    change (0 : Nat)=1 at hh
    omega
  have hNew : B537P13LateHeadData Q B R29 :=
    { late_zero := hLate
      six_head := hSix
      closing := hClosing
      feedback := hFeedback
      q19_head_four := hRHead
      four_maps := hFourMapsKeep
      q25_following_forward_zero := by
        simpa only [hX10,List.tail_cons] using hDForward
      q27_following_forward_one := by
        simpa only [hY7,List.tail_cons] using hFForward
      q25_following_nonempty := by
        simpa only [hX10,List.tail_cons] using hDNe
      q27_following_nonempty := by
        simpa only [hY7,List.tail_cons] using hFNe }
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hNext,hEarlier,hCoupled,hHeads,
    hFixed,hPairs,hFourTail,hNoFourteen,hZeroNineKeep,hThirteen,hFollowing,
    hClosingOld,hTen,hNoTen,hFive,hFour,hNew⟩

#print axioms closing_b537_original_p13_late_four_six_four_ten
end B537OriginalP13LateFourSixFourTen
end UniformCapLeftTailDynamics
