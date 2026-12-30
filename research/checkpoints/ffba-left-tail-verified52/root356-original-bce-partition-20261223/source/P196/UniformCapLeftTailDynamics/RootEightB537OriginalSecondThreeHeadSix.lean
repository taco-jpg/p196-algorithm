import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixHeadSix
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalEightSixLateExclusion

/-! Preserve all eleven original raw26 records and the surviving phase7
second3 prefix while adjoining the unrestricted original head6 record.
The original guards and SAME Q/B/n remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537OriginalEightSixLateExclusion B537OriginalRawTwentySixHeadSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalSecondThreeHeadSix

theorem closing_b537_raw_twenty_six_phase7_second_head_six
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
      (Q 7).take 7=[8,13,12,16,8,9,3] ∧
      B537OriginalHeadSixData Q R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
      hPhaseSeven,hPhaseSix,hFour,hTwo,hSecond⟩ :=
    closing_b537_raw_twenty_six_phase7_second
      Q h B n R29 hWhole h29 hB9 hPrefix
  obtain ⟨_,_,_,_,hHeadSix⟩ :=
    closing_b537_original_raw_twenty_six_head_six
      Q h B n R29 hWhole h29 hB9 hPrefix
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFourCell,hSix,hSeventeen,
    hPhaseSeven,hPhaseSix,hFour,hTwo,hSecond,hHeadSix⟩

#print axioms closing_b537_raw_twenty_six_phase7_second_head_six
end B537OriginalSecondThreeHeadSix
end UniformCapLeftTailDynamics
