import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeElevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalQ9RawThreeNine

/-! Preserve every original B537 field and attach the eleven-cell Q9
prefix with its exact residual carry, conditional on original raw3.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open PhaseEighteenPenultimate
open B537Q9FourCellRigidity B537Q9RawThreeFifthSameWord
open B537Q9RawThreeSixthSameWord B537Q9RawThreeSixthEightSameWord
open B537Q9RawThreeNineSameWord B537Q9RawThreeElevenSameWord
open B537OriginalQ9RawThreeNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalQ9RawThreeEleven

theorem closing_b537_original_q9_raw_three_eleven
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseSixteenEighteenTrace Q B ∧
      PhaseEighteenTwentyTrace Q
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) ∧
      PhaseEighteenPenultimateData (Q 17) (Q 19) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        ¬(((Q 11).drop 10).headD 0=7 ∧
          exitCarry ((Q 11).drop 10).tail.reverse 1=1)) ∧
      ((Q 17).drop 9).headD 0≠7 ∧
      ((PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
          Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2) ∨
        (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∧
          Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6)) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        Q9RawThreeFifthResidual (Q 9) ((Q 11).drop 6)) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        Q9RawThreeSixthResidual (Q 9) ((Q 11).drop 9)) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        Q9RawThreeSixthEightResidual (Q 9) ((Q 11).drop 9)) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        Q9RawThreeNineResidual (Q 9) ((Q 11).drop 9)) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        Q9RawThreeElevenResidual (Q 9) ((Q 11).drop 10)) := by
  obtain ⟨hWhole',h24,hCover,hData,h16,h18,hPenultimate,hMiddle,hSeven,
    hQ9,hFifth,hSixth,hEight,hNine⟩ :=
    closing_b537_original_q9_raw_three_nine Q h B n R29 hWhole h29 hB9
  have hEleven : PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
      Q9RawThreeElevenResidual (Q 9) ((Q 11).drop 10) := by
    intro hFirst
    have hTake10 : (Q 11).take 10=[9,11,10,4,3,10,17,12,11,14] := by
      have hTake := congrArg Prod.fst hFirst
      simpa [b537Q11ZeroFirstRow] using hTake
    have hR : (Q 11).drop 10≠[] := hData.heads.1
    have hHead : ((Q 11).drop 10).headD 0≤8 := by
      rcases hData.heads.2.2.2.2 with hCase | hCase | hCase | hCase | hCase <;> omega
    exact (closing_q11_raw_three_eleven Q B n hWhole' hTake10 hR hHead).2.2.2.2.2.2
  exact ⟨hWhole',h24,hCover,hData,h16,h18,hPenultimate,hMiddle,hSeven,
    hQ9,hFifth,hSixth,hEight,hNine,hEleven⟩

#print axioms closing_b537_original_q9_raw_three_eleven
end B537OriginalQ9RawThreeEleven
end UniformCapLeftTailDynamics
