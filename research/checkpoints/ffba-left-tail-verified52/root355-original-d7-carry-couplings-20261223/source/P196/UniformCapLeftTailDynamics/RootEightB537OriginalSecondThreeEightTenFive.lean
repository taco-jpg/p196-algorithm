import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixRemainingCases
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdPhaseSevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourEightTenFive

/-! Original raw26 second3/8,10,5 predecessor attachment.
Every original guard and complete earlier record remain. The two new
phase4 source continuations retain the SAME phase6 suffix L.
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
namespace B537OriginalSecondThreeEightTenFive

abbrev SecondThreeEarlierData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop :=
  ClosingOpeningWholeState Q B n ∧
    B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
    B537ZeroOriginalResidualData Q B ∧
    Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
    SixResidual (Q 9) ((Q 11).drop 9) ∧
    SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
    RawTwentySixPhaseSevenResidual Q ∧
    PhaseSixFourResidual (Q 5) ((Q 7).drop 4++[4]) ∧
    PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
    PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
    RawTwentySixRemainingCases Q

structure SecondThreeEightTenFiveOriginalData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  earlier : SecondThreeEarlierData Q B n R29
  late :
    (Q 7).take 7=[8,13,12,16,8,9,3] →
    (Q 5).take 7=[3,7,13,9,8,10,5] →
    ∃ L,
      Q 5=3::7::13::9::8::10::5::L ∧ (Q 5).drop 7=L ∧
      bounded L ∧ bounded (aligned L 0 1) ∧
      exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 2 ∧
      paddedScan (aligned L 0 1) 1 0
        (2+exitCarry (aligned L 0 1).reverse 0) 2=(Q 7).drop 7++[4] ∧
      EightTenFiveResidual ((Q 3).drop 4) (L++[10]) ∧
      ((Q 3).take 7=[10,12,8,5,8,6,1] ∨
        (Q 3).take 7=[10,12,8,5,8,6,5])

theorem closing_b537_original_second_three_eight_ten_five
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    SecondThreeEightTenFiveOriginalData Q B n R29 := by
  have hOld := closing_b537_raw_twenty_six_remaining_cases
    Q h B n R29 hWhole h29 hB9 hPrefix
  refine { earlier := hOld, late := ?_ }
  intro hSecond hFifth
  have hQ11Word : Q 11=9::11::10::8::13::10::3::7::12::9::(Q 11).drop 10 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 10 (Q 11)).symm
  have hPrefixNine : (Q 11).take 9=[9,11,10,8,13,10,3,7,12] :=
    congrArg (fun L : List Nat => L.take 9) hQ11Word
  have hQ5Word : Q 5=3::7::13::9::8::10::5::(Q 5).drop 7 := by
    simpa only [hFifth,List.cons_append,List.nil_append] using
      (List.take_append_drop 7 (Q 5)).symm
  have hQ5Drop : (Q 5).drop 4=8::10::5::(Q 5).drop 7 := by
    have hh := congrArg (fun A : List Nat => A.drop 4) hQ5Word
    simpa only [List.drop_succ_cons,List.drop_zero] using hh
  have hCases := (closing_q7_raw_twenty_six_phase6_three_cells
    Q B n 3 hWhole hPrefixNine (Or.inl rfl) hSecond).2
  obtain ⟨L,hL,hBranches⟩ := hCases
  rcases hBranches with
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩ |
    ⟨hz,hAWord,hLImage,hLReverse,hLState,hMap6⟩
  · have hJoin : 8::10::5::L=8::10::5::(Q 5).drop 7 :=
      hAWord.symm.trans hQ5Drop
    have hLCanonical : L=(Q 5).drop 7 :=
      (List.cons.inj (List.cons.inj (List.cons.inj hJoin).2).2).2
    have hQ5Full : Q 5=3::7::13::9::8::10::5::L := by
      simpa only [hLCanonical] using hQ5Word
    obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,
        hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ := hOld
    obtain ⟨T,hQ3Word,hT,hTImage,hTReverse,hTState,hMap4⟩ := hFour
    have hDrop3 : (Q 3).drop 4=T := by
      have hh := congrArg (fun A : List Nat => A.drop 4) hQ3Word
      simpa only [List.drop_succ_cons,List.drop_zero] using hh
    have hTarget : (Q 5).drop 4++[10]=8::10::5::(L++[10]) := by
      simpa only [List.cons_append] using
        congrArg (fun A : List Nat => A++[10]) hAWord
    have hR : L++[10]≠[] := by simp
    have hRawCut := phase4_eight_ten_five_complete_cut T (L++[10]) hR
      hT hTImage hTReverse hTState (hMap4.trans hTarget)
    have hCut : EightTenFiveResidual ((Q 3).drop 4) (L++[10]) := by
      simpa only [hDrop3] using hRawCut
    have hQ3Tail : Q 3=10::12::8::5::(Q 3).drop 4 := by
      simpa only [hDrop3] using hQ3Word
    have hPrefixChoices :
        (Q 3).take 7=[10,12,8,5,8,6,1] ∨
          (Q 3).take 7=[10,12,8,5,8,6,5] := by
      obtain ⟨A,hA,hAImage,hSourceCases⟩ := hCut
      rcases hSourceCases with hOne|hFive
      · have hFull : Q 3=10::12::8::5::8::6::1::A := by
          simpa only [hOne.1] using hQ3Tail
        left
        simpa only [List.take_succ_cons,List.take_zero] using
          congrArg (fun S : List Nat => S.take 7) hFull
      · have hFull : Q 3=10::12::8::5::8::6::5::A := by
          simpa only [hFive.1] using hQ3Tail
        right
        simpa only [List.take_succ_cons,List.take_zero] using
          congrArg (fun S : List Nat => S.take 7) hFull
    exact ⟨L,hQ5Full,hLCanonical.symm,hL,hLImage,hLReverse,hLState,
      hMap6,hCut,hPrefixChoices⟩
  · have hJoin : 8::14::15::L=8::10::5::(Q 5).drop 7 :=
      hAWord.symm.trans hQ5Drop
    have hBad : (14 : Nat)=10 := (List.cons.inj (List.cons.inj hJoin).2).1
    omega
  · omega
  · omega

#print axioms closing_b537_original_second_three_eight_ten_five
end B537OriginalSecondThreeEightTenFive
end UniformCapLeftTailDynamics
