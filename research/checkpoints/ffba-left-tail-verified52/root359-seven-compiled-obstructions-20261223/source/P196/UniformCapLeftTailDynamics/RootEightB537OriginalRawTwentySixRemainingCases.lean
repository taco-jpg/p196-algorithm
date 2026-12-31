import P196.UniformCapLeftTailDynamics.RootEightB537OriginalP13Exclusion
import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixFirstPhaseSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixThirdTwoPairs
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixEightSixSeventeen

/-! Compose the guarded P13 exclusion with the existing exact original
raw26 covers. The remaining Q7 second case and Q5 eight-six-seventeen
case remain explicit; seven-seven now has its positive Q9 tail port.
No inverse query or prefix evaluation is repeated.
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
namespace B537OriginalRawTwentySixRemainingCases

def RawTwentySixSevenPositiveData (Q : Nat → List Nat) : Prop :=
  SevenSevenNextWords Q ∧ exitCarry ((Q 9).drop 11).reverse 1=1 ∧
    ((Q 11).drop 10).headD 0=7

def RawTwentySixRemainingCases (Q : Nat → List Nat) : Prop :=
  (Q 7).take 7=[8,13,12,16,8,9,3] ∨
    ((Q 7).take 7=[8,13,12,16,8,9,7] ∧
      (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] ∧
      RawTwentySixSevenPositiveData Q) ∨
    ((Q 7).take 7=[8,13,12,16,8,9,7] ∧
      (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,17] ∧
      Terminal16State ((Q 5).drop 11++[10,13]) 10)

theorem closing_b537_raw_twenty_six_seven_seven_positive_port
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧ B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ RawTwentySixSevenPositiveData Q := by
  obtain ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,hNext⟩ :=
    closing_b537_raw_twenty_six_seven_seven_next
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hParentNine : PhaseNineElevenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1
  have hQ9 : bounded (Q 9) := hParentNine.2.2.1
  have hTail : bounded ((Q 9).drop 11) := by
    intro x hx
    apply hQ9 x
    rw [←List.take_append_drop 11 (Q 9)]
    exact List.mem_append.mpr (Or.inr hx)
  have hBit : exitCarry ((Q 9).drop 11).reverse 1≤1 :=
    exit_bound ((Q 9).drop 11).reverse 1 (by decide)
      (fun x hx => hTail x (List.mem_reverse.mp hx))
  have hNotZero : exitCarry ((Q 9).drop 11).reverse 1≠0 := by
    intro hPort
    exact closing_b537_original_p13_impossible
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven hPort
  have hPortOne : exitCarry ((Q 9).drop 11).reverse 1=1 := by omega
  have hHeadSeven : ((Q 11).drop 10).headD 0=7 := by
    simpa only [hPortOne,Nat.reduceAdd] using hNext.2.2.2
  exact ⟨hWholeKeep,hPhase24,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
    hNext,hPortOne,hHeadSeven⟩

theorem closing_b537_raw_twenty_six_remaining_cases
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
      RawTwentySixRemainingCases Q := by
  have hQ11Word : Q 11=9::11::10::8::13::10::3::7::12::9::(Q 11).drop 10 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 10 (Q 11)).symm
  have hPrefixNine : (Q 11).take 9=[9,11,10,8,13,10,3,7,12] :=
    congrArg (fun L : List Nat => L.take 9) hQ11Word
  obtain ⟨hWholeOld,hFourCell,hSix,hSeventeen,hPhaseSeven,hPhaseSix,hFour,hTwo,hQ7Cases⟩ :=
    closing_q11_raw_twenty_six_phase7_two_cases Q B n hWhole hPrefixNine
  obtain ⟨hWholeOriginal,hPhase24,hCoverage,hZero⟩ :=
    closing_b537_original_zero_three_map_transport Q h B n R29 hWhole h29 hB9
  have hRemaining : RawTwentySixRemainingCases Q := by
    rcases hQ7Cases with hSecond|hThird
    · exact Or.inl hSecond
    · obtain ⟨_,_,_,_,_,_,_,_,_,hPhaseFiveCases⟩ :=
        closing_b537_raw_twenty_six_third_two_phase5_words
          Q h B n R29 hWhole h29 hB9 hPrefix hThird
      rcases hPhaseFiveCases with hSeven|hEightSix
      · obtain ⟨_,_,_,_,_,_,_,_,_,hPositive⟩ :=
          closing_b537_raw_twenty_six_seven_seven_positive_port
            Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
        exact Or.inr (Or.inl ⟨hThird,hSeven,hPositive⟩)
      · obtain ⟨_,_,_,_,_,_,_,_,_,hTerminal,hSeventeenWord⟩ :=
          closing_b537_raw_twenty_six_eight_six_seventeen
            Q h B n R29 hWhole h29 hB9 hPrefix hThird hEightSix
        exact Or.inr (Or.inr ⟨hThird,hSeventeenWord,hTerminal⟩)
  exact ⟨hWhole,hPhase24,hCoverage,hZero,hFourCell,hSix,hSeventeen,hPhaseSeven,
    hPhaseSix,hFour,hTwo,hRemaining⟩

#print axioms closing_b537_raw_twenty_six_seven_seven_positive_port
#print axioms closing_b537_raw_twenty_six_remaining_cases
end B537OriginalRawTwentySixRemainingCases
end UniformCapLeftTailDynamics
