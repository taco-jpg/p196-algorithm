import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenHeadPositiveExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSecondLateExclusion

/-! Remove the complete original raw26 seven-seven branch. Its s1 arm
was already excluded; the complementary original s0 arm now contradicts
the SAME phase24/26/28 terminal state. Both other original alternatives
and every earlier whole-parent record remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen
open B537OriginalRawTwentySixRemainingCases
open B537OriginalSevenHeadPositiveExclusion B537OriginalSecondLateExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSevenSevenExclusion

theorem closing_b537_raw_twenty_six_seven_seven_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) : False := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
      hPositive,hData⟩ :=
    closing_b537_raw_twenty_six_seven_head_source_port_zero
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hPorts := hData.earlier.earlier.head_ports
  have hLateOne : exitCarry ((Q 19).drop 9).reverse 0=1 := by
    have hSum := hPorts.complementary_ports
    have hZeroPort := hData.source_port_zero
    omega
  exact b537_original_second_late_impossible
    Q B R29 h29 hEntrance hPorts.late hLateOne

def RawTwentySixAfterSevenSevenCases (Q : Nat → List Nat) : Prop :=
  (Q 7).take 7=[8,13,12,16,8,9,3] ∨
    ((Q 7).take 7=[8,13,12,16,8,9,7] ∧
      (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,17] ∧
      Terminal16State ((Q 5).drop 11++[10,13]) 10)

theorem closing_b537_raw_twenty_six_after_seven_seven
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
      RawTwentySixAfterSevenSevenCases Q := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hRemaining⟩ :=
    closing_b537_raw_twenty_six_remaining_cases
      Q h B n R29 hWhole h29 hB9 hPrefix
  have hLast : RawTwentySixAfterSevenSevenCases Q := by
    rcases hRemaining with hSecond|hOther
    · exact Or.inl hSecond
    · rcases hOther with ⟨hThird,hSeven,hPositive⟩|hEightSix
      · exact False.elim (closing_b537_raw_twenty_six_seven_seven_impossible
          Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven)
      · exact Or.inr hEightSix
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
    hPhaseSeven,hPhaseSix,hFour,hTwo,hLast⟩

#print axioms closing_b537_raw_twenty_six_seven_seven_impossible
#print axioms closing_b537_raw_twenty_six_after_seven_seven
end B537OriginalSevenSevenExclusion
end UniformCapLeftTailDynamics
