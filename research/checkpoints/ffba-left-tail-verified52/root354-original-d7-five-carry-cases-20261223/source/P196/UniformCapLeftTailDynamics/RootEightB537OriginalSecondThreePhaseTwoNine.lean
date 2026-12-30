import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondThreeRemaining
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoEightEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoStateNineEightEightCut

/-! Preserve the complete original second3 record and couple its forced
Q3 prefix to the SAME phase2 source. The state5 arm is excluded;
the surviving state9 arm retains its three complete two-cell cuts.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates CarryAnnotatedPrefixInverse
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroResidualSources B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
open B537Q11ZeroHeadScalar B537Q11ZeroOriginalTransport
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs B537ThirdResidualEightNineHeadFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseNineElevenSameWordPredecessor PhaseSevenNineSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537RawTwentySixFirstPhaseSevenExclusion B537PhaseSixThirteenTwelveSixteen
open B537OriginalRawTwentySixThirdTwoPairs B537OriginalRawTwentySixEightSixSeventeen
open B537OriginalRawTwentySixSevenSevenNext B537OriginalP13Exclusion

open B537PhaseSixEightNineThreeSeven B537RawTwentySixThirdPhaseSevenSameWord
open B537OriginalRawTwentySixRemainingCases B537PhaseFourEightTenFive

open B537OriginalSecondThreeEightTenFive
open B537OriginalSecondThreeEightTenFiveExclusion
open B537PhaseFourEightFourteenFifteen
open B537OriginalSecondThreeRemaining B537PhaseTwoEightEightExclusion
open B537PhaseTwoStateNineEightEightCut
namespace B537OriginalSecondThreePhaseTwoNine

structure SecondThreePhaseTwoNineOriginalData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  earlier : SecondThreeRemainingOriginalData Q B n R29
  late : (Q 7).take 7=[8,13,12,16,8,9,3] →
    ∃ S,
      Q 1=12::12::10::15::S ∧ (Q 1).drop 4=S ∧
      bounded S ∧ bounded (aligned S 1 0) ∧
      exitCarry S 1=0 ∧ exitCarry S.reverse 0=1 ∧
      Terminal16State (S++[10]) 9 ∧
      (Q 3).drop 4++[16]=8::8::((Q 3).drop 6++[16]) ∧
      (Q 3).drop 6++[16]≠[] ∧
      paddedScan (aligned S 1 0) 1 0
        (2+exitCarry (aligned S 1 0).reverse 0) 8=
          8::8::((Q 3).drop 6++[16]) ∧
      PhaseTwoStateNineEightEightResidual S ((Q 3).drop 6++[16])

theorem closing_b537_original_second_three_phase2_nine
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    SecondThreePhaseTwoNineOriginalData Q B n R29 := by
  have hData := closing_b537_original_second_three_remaining
    Q h B n R29 hWhole h29 hB9 hPrefix
  refine { earlier := hData, late := ?_ }
  intro hSecond
  obtain ⟨L,hQ5,hLCanonical,hL,hLImage,hLReverse,hLState,hMap6,
      hCut4,hChoices⟩ := hData.late hSecond
  obtain ⟨d,D,hQ3Word⟩ :
      ∃ d D, Q 3=10::12::8::5::8::8::d::D := by
    rcases hChoices with hFour|hEight
    · refine ⟨4,(Q 3).drop 7,?_⟩
      simpa only [hFour,List.cons_append,List.nil_append] using
        (List.take_append_drop 7 (Q 3)).symm
    · refine ⟨8,(Q 3).drop 7,?_⟩
      simpa only [hEight,List.cons_append,List.nil_append] using
        (List.take_append_drop 7 (Q 3)).symm
  have hDrop4 : (Q 3).drop 4=8::8::d::D := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      congrArg (fun A : List Nat => A.drop 4) hQ3Word
  have hDrop6 : (Q 3).drop 6=d::D := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      congrArg (fun A : List Nat => A.drop 6) hQ3Word
  have hTarget : (Q 3).drop 4++[16]=8::8::((Q 3).drop 6++[16]) := by
    simpa only [hDrop6,List.cons_append] using
      congrArg (fun A : List Nat => A++[16]) hDrop4
  have hR : (Q 3).drop 6++[16]≠[] := by simp
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ := hData.earlier
  obtain ⟨S,hS,hSImage,hForward,hBranches⟩ := hTwo
  rcases hBranches with
    ⟨hQ1Word,hSReverse,hSState,hMap2⟩ |
    ⟨hQ1Word,hSReverse,hSState,hMap2⟩
  · exact False.elim (phase2_state_five_target_eight_eight_impossible
      S ((Q 3).drop 6++[16]) hR hS hSImage hSReverse hSState
      (hMap2.trans hTarget))
  · have hSCanonical : (Q 1).drop 4=S := by
      simpa only [List.drop_succ_cons,List.drop_zero] using
        congrArg (fun A : List Nat => A.drop 4) hQ1Word
    have hFullMap := hMap2.trans hTarget
    have hSourceCut := phase2_state_nine_target_eight_eight_complete_cut
      S ((Q 3).drop 6++[16]) hR hS hSImage hSReverse hSState hFullMap
    exact ⟨S,hQ1Word,hSCanonical,hS,hSImage,hForward,hSReverse,
      hSState,hTarget,hR,hFullMap,hSourceCut⟩

#print axioms closing_b537_original_second_three_phase2_nine
end B537OriginalSecondThreePhaseTwoNine
end UniformCapLeftTailDynamics
