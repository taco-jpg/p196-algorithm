import P196.UniformCapLeftTailDynamics.RootEightB537SecondZeroSixNextTwelve
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport

/-! Attach the terminal4 head6 successor constraint to the original raw26 parent.
The ReturningLeftCap, phase29 entrance and original B-prefix premises are
retained. Both source/image suffix endpoints and the complete phase12 map
remain explicit. SOURCE_ONLY_NATIVE_PENDING. -/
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
open B537Q11ZeroOriginalTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalRawTwentySixSixNextTwelve
open B537SecondZeroSixNextTwelve

theorem closing_b537_raw_twenty_six_six_next_twelve
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hRow : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hHead : ((Q 11).drop 10).headD 0=6) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      ∃ A D, (Q 11).drop 10=6::12::A ∧ (Q 13).drop 10=4::9::D ∧
        bounded A ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
        exitCarry A.reverse 1=0 ∧ bounded D ∧ exitCarry D.reverse 0=1 ∧
        Terminal16State (12::(A++[10,13])) 2 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=D++[4] := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hData := hOriginal.2.2.2
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  obtain ⟨hEarlier,hQ10,hQ11,hMap10,hForward11,hReverse11,hRow12,
    hTerminal11,hWhole11,hLength11,hLength12⟩ := hEleven.1
  have hSplit : Q 11=b537Q11ZeroSecondPrefix++(Q 11).drop 10 := by
    simpa only [hRow,b537Q11ZeroSecondPrefix] using
      (List.take_append_drop 10 (Q 11)).symm
  have hTailTerminal := b537_q11_zero_second_terminal_tail ((Q 11).drop 10)
    (by rw [←hSplit]; exact hTerminal11)
  exact ⟨hWhole,hOriginal.2.1,hOriginal.2.2.1,hData,
    b537_second_zero_six_next_twelve
      ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
      hData.heads hData.source_bounded hData.q13_bounded
      hData.phase12_image_bounded hData.phase12_complete hTailTerminal hHead⟩

#print axioms closing_b537_raw_twenty_six_six_next_twelve
end B537OriginalRawTwentySixSixNextTwelve
end UniformCapLeftTailDynamics
