import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixEightSixSeventeen
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstLateForced
import P196.UniformCapLeftTailDynamics.RootEightB537ThirdEightSixLateExclusion

/-! Remove the complete original raw26 eight-six alternative using its
retained SAME phase6/8/10 maps and the forced original phase17 head bound.
The final result preserves all eleven prior records and the remaining
Q7 second3 prefix. No original second3 exclusion is asserted here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537Q11ZeroTerminalTails B537Q11ZeroResidualSources
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen
open B537OriginalSevenSevenExclusion B537OriginalFirstLateForced
open B537ThirdEightSixLateExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalEightSixLateExclusion

theorem closing_b537_raw_twenty_six_eight_six_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hEightSix : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6]) : False := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hZero := hOriginal.2.2.2
  have hSmall := closing_b537_original_phase17_tail_head_le_seven
    Q h B n R29 hWhole h29 hB9
  have hZState : Terminal16State ((Q 11).drop 10++[10,13]) 4 := by
    rcases hZero.original_row_terminal with hFirst|hSecond
    · have hFirstPrefix : (Q 11).take 10=b537Q11ZeroFirstPrefix :=
        congrArg (fun row : EndpointRow => row.1) hFirst.1
      have hBad : b537Q11ZeroFirstPrefix=[9,11,10,8,13,10,3,7,12,9] :=
        hFirstPrefix.symm.trans hPrefix
      exact False.elim ((by decide :
        b537Q11ZeroFirstPrefix≠[9,11,10,8,13,10,3,7,12,9]) hBad)
    · exact hSecond.2
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hPairs⟩ := hCurrent.2.2.2.2.2
  obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hPairs
  rcases hBranches with
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩
  · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] := by
      simp only [hQ5Word,hFWord,List.take_succ_cons,List.take_zero]
    have hBad : (8 : Nat)=7 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hEightSix.symm.trans hOther)
    omega
  · exact third_eight_six_small_phase17_impossible
      L T J ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
      hZero.heads hZero.tail_maps hZero.tail_terminal
      hZero.source_bounded hZero.q13_bounded hZero.phase12_image_bounded
      hZState hZero.phase12_complete hSmall
      hL hLImage hLr hLTerminal hMapL
      hT hTImage hTr hTTerminal hMapT
      hJ hJImage hJr hJTerminal hMapJ
  · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,9] := by
      simp only [hQ5Word,hFWord,List.take_succ_cons,List.take_zero]
    have hBad : (6 : Nat)=9 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 10).headD 0) (hEightSix.symm.trans hOther)
    omega

theorem closing_b537_raw_twenty_six_phase7_second
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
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
      (Q 7).take 7=[8,13,12,16,8,9,3] := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hCases⟩ :=
    closing_b537_raw_twenty_six_after_seven_seven
      Q h B n R29 hWhole h29 hB9 hPrefix
  have hSecond : (Q 7).take 7=[8,13,12,16,8,9,3] := by
    rcases hCases with hSecond|⟨hThird,hSeventeenPrefix,hTerminal⟩
    · exact hSecond
    · have hFiveWord :
          Q 5=[3,7,13,9,8,10,7,12,9,8,6,17]++(Q 5).drop 12 := by
        simpa only [hSeventeenPrefix] using (List.take_append_drop 12 (Q 5)).symm
      have hEleven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6] :=
        congrArg (fun xs : List Nat => xs.take 11) hFiveWord
      exact False.elim (closing_b537_raw_twenty_six_eight_six_impossible
        Q h B n R29 hWhole h29 hB9 hPrefix hThird hEleven)
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
    hPhaseSeven,hPhaseSix,hFour,hTwo,hSecond⟩

#print axioms closing_b537_raw_twenty_six_eight_six_impossible
#print axioms closing_b537_raw_twenty_six_phase7_second
end B537OriginalEightSixLateExclusion
end UniformCapLeftTailDynamics
