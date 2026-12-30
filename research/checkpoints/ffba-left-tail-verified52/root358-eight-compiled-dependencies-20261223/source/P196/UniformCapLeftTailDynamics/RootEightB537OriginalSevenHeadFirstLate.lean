import P196.UniformCapLeftTailDynamics.RootEightB537OriginalSevenHeadLatePort
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstLateClosing

/-! Attach the remaining head7 source-port1 arm to its SAME original
phase26/28 residuals. The source-port condition remains an implication,
so the original caller guards and the other head7 arm are unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseEighteenPrefix PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyFourTwentyEightHighThreeRows
open PhaseTwentyFourTwentyEightHighThreePhysical
open ClosingOpeningSameWordPredecessor
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537LateZeroPrefixAlgebra B537LateZeroCorrelation
open B537OriginalLateZeroCorrelation B537LateZeroPhaseEighteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open B537OriginalRawTwentySixSevenSevenNext
open B537OriginalRawTwentySixRemainingCases B537OriginalPhaseEighteenTail
open B537SevenHeadLatePort B537RawTwentySixThirdCorrelatedPairs
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537OriginalSevenHeadLatePort B537OriginalFirstLateClosing
open B537OriginalSixHeadLateClosing
namespace B537OriginalSevenHeadFirstLate

structure B537SevenHeadFirstLateData
    (Q : Nat → List Nat) (B R29 : List Nat) : Prop where
  head_ports : B537SevenHeadLateData Q B
  first_closing :
    exitCarry ((Q 11).drop 10).tail.reverse 1=1 →
      B537FirstLateClosingData Q R29

theorem closing_b537_raw_twenty_six_seven_head_first_late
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
      ThirdTenthPairData Q ∧ RawTwentySixSevenPositiveData Q ∧
      B537SevenHeadFirstLateData Q B R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
      hPositive,hHeadLate⟩ :=
    closing_b537_raw_twenty_six_seven_head_late_ports
      Q h B n R29 hWhole h29 hB9 hPrefix hThird hSeven
  have hFirst :
      exitCarry ((Q 11).drop 10).tail.reverse 1=1 →
        B537FirstLateClosingData Q R29 := by
    intro hOne
    have hPort : exitCarry ((Q 19).drop 9).reverse 0=0 := by
      have hh := hHeadLate.complementary_ports
      omega
    exact b537_original_first_late_closing_of_port_zero
      Q B R29 h29 hEntrance hHeadLate.late hPort
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,hFour,hTwo,hNine,hMarked,hPairs,
    hPositive,hHeadLate,hFirst⟩

#print axioms closing_b537_raw_twenty_six_seven_head_first_late
end B537OriginalSevenHeadFirstLate
end UniformCapLeftTailDynamics
