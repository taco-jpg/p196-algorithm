import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeNineSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalQ9RawThreeSixthEight

/-! Preserve the full original B537 packet and force the raw3 Q9 nine-cell prefix.
All original row alternatives, maps, ports and independent cuts remain.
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
open B537OriginalQ9RawThreeSixth B537Q9RawThreeSixthSameWord
open B537Q9RawThreeSixthEightSameWord
open B537OriginalQ9RawThreeSixthEight B537Q9RawThreeNineSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalQ9RawThreeNine

theorem closing_b537_original_q9_raw_three_nine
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
        Q9RawThreeNineResidual (Q 9) ((Q 11).drop 9)) := by
  obtain ⟨hWhole',h24,hCover,hData,h16,h18,hPenultimate,hMiddle,hSeven,hQ9,hFifth,hSixth,hEight⟩ :=
    closing_b537_original_q9_raw_three_sixth_eight Q h B n R29 hWhole h29 hB9
  have hNine : PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
      Q9RawThreeNineResidual (Q 9) ((Q 11).drop 9) := by
    intro hFirst
    have hTake10 : (Q 11).take 10=b537Q11ZeroFirstRow.1 :=
      congrArg Prod.fst hFirst
    have hPrefix9 : (Q 11).take 9=[9,11,10,4,3,10,17,12,11] := by
      have hNine := congrArg (fun xs : List Nat => xs.take 9) hTake10
      simpa [List.take_take,b537Q11ZeroFirstRow] using hNine
    exact (closing_q11_raw_three_nine Q B n hWhole' hPrefix9).2.2.2.2.2
  exact ⟨hWhole',h24,hCover,hData,h16,h18,hPenultimate,hMiddle,hSeven,
    hQ9,hFifth,hSixth,hEight,hNine⟩

#print axioms closing_b537_original_q9_raw_three_nine
end B537OriginalQ9RawThreeNine
end UniformCapLeftTailDynamics
