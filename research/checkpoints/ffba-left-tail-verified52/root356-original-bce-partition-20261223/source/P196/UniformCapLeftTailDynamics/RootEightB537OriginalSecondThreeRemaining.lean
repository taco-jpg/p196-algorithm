import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondThreeEightTenFiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourEightFourteenFifteen

/-! Preserve the original raw26 record and restrict its second3 arm
to8,14,15 with the complete phase4 and phase6 suffix maps.
The excluded8,10,5 arm is reused through its original theorem.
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
namespace B537OriginalSecondThreeRemaining

structure SecondThreeRemainingOriginalData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  earlier : SecondThreeEarlierData Q B n R29
  late : (Q 7).take 7=[8,13,12,16,8,9,3] →
    ∃ L,
      Q 5=3::7::13::9::8::14::15::L ∧ (Q 5).drop 7=L ∧
      bounded L ∧ bounded (aligned L 1 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 8 ∧
      paddedScan (aligned L 1 1) 1 0
        (2+exitCarry (aligned L 1 1).reverse 0) 2=(Q 7).drop 7++[4] ∧
      EightFourteenFifteenResidual ((Q 3).drop 4) (L++[10]) ∧
      ((Q 3).take 7=[10,12,8,5,8,8,4] ∨
        (Q 3).take 7=[10,12,8,5,8,8,8])

theorem closing_b537_original_second_three_remaining
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    SecondThreeRemainingOriginalData Q B n R29 := by
  have hOld := closing_b537_raw_twenty_six_remaining_cases
    Q h B n R29 hWhole h29 hB9 hPrefix
  refine { earlier := hOld, late := ?_ }
  intro hSecond
  have hQ11Word : Q 11=9::11::10::8::13::10::3::7::12::9::(Q 11).drop 10 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 10 (Q 11)).symm
  have hPrefixNine : (Q 11).take 9=[9,11,10,8,13,10,3,7,12] :=
    congrArg (fun A : List Nat => A.take 9) hQ11Word
  have hCases := (closing_q7_raw_twenty_six_phase6_three_cells
    Q B n 3 hWhole hPrefixNine (Or.inl rfl) hSecond).2
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ := hOld
  obtain ⟨A0,hQ5Base,hA0,hA0Image,hA0r,hA0ImageReverse,hA0State,hBaseMap6⟩ :=
    hPhaseSix
  have hDrop5 : (Q 5).drop 4=A0 := by
    have hh := congrArg (fun A : List Nat => A.drop 4) hQ5Base
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have hQ5Tail : Q 5=3::7::13::9::(Q 5).drop 4 := by
    simpa only [hDrop5] using hQ5Base
  obtain ⟨L,hL,hBranches⟩ := hCases
  rcases hBranches with
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩
  · have hQ5Full : Q 5=3::7::13::9::8::10::5::L := by
      simpa only [hAWord] using hQ5Tail
    have hFifth : (Q 5).take 7=[3,7,13,9,8,10,5] := by
      simpa only [List.take_succ_cons,List.take_zero] using
        congrArg (fun A : List Nat => A.take 7) hQ5Full
    exact False.elim (closing_b537_original_second_three_eight_ten_five_impossible
      Q h B n R29 hWhole h29 hB9 hPrefix hSecond hFifth)
  · have hQ5Full : Q 5=3::7::13::9::8::14::15::L := by
      simpa only [hAWord] using hQ5Tail
    have hLCanonical : (Q 5).drop 7=L := by
      have hh := congrArg (fun A : List Nat => A.drop 7) hQ5Full
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    obtain ⟨T,hQ3Word,hT,hTImage,hTReverse,hTState,hMap4⟩ := hFour
    have hDrop3 : (Q 3).drop 4=T := by
      have hh := congrArg (fun A : List Nat => A.drop 4) hQ3Word
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    have hTarget : (Q 5).drop 4++[10]=8::14::15::(L++[10]) := by
      simpa only [List.cons_append] using
        congrArg (fun A : List Nat => A++[10]) hAWord
    have hR : L++[10]≠[] := by simp
    have hRawCut := phase4_eight_fourteen_fifteen_complete_cut
      T (L++[10]) hR hT hTImage hTReverse hTState (hMap4.trans hTarget)
    have hCut : EightFourteenFifteenResidual ((Q 3).drop 4) (L++[10]) := by
      simpa only [hDrop3] using hRawCut
    have hQ3Tail : Q 3=10::12::8::5::(Q 3).drop 4 := by
      simpa only [hDrop3] using hQ3Word
    have hChoices :
        (Q 3).take 7=[10,12,8,5,8,8,4] ∨
          (Q 3).take 7=[10,12,8,5,8,8,8] := by
      obtain ⟨A,hA,hAImage,hSourceCases⟩ := hCut
      rcases hSourceCases with hFourCase|hEightCase
      · have hFull : Q 3=10::12::8::5::8::8::4::A := by
          simpa only [hFourCase.1] using hQ3Tail
        left
        simpa only [List.take_succ_cons,List.take_zero] using
          congrArg (fun S : List Nat => S.take 7) hFull
      · have hFull : Q 3=10::12::8::5::8::8::8::A := by
          simpa only [hEightCase.1] using hQ3Tail
        right
        simpa only [List.take_succ_cons,List.take_zero] using
          congrArg (fun S : List Nat => S.take 7) hFull
    exact ⟨L,hQ5Full,hLCanonical,hL,hLImage,hLReverse,hLState,
      hMap6,hCut,hChoices⟩
  · omega
  · omega

#print axioms closing_b537_original_second_three_remaining
end B537OriginalSecondThreeRemaining
end UniformCapLeftTailDynamics
