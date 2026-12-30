import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport
import P196.UniformCapLeftTailDynamics.RootEightPhaseEighteenPenultimate

/-! Extend the original B537 residual packet with the actual phase18
right-end restriction, preserving the SAME Q, B, n, phase29 entrance,
complete original cover, and every existing residual map and port.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open PhaseEighteenPenultimate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalPhaseEighteenPenultimate

theorem closing_b537_original_zero_phase18_penultimate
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
      PhaseEighteenPenultimateData (Q 17) (Q 19) := by
  have hOld := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hTrace : PhaseSixteenEighteenTrace Q B := hState.1.2.1
  have hNew := returning_phase17_nineteen_penultimate Q h B hTrace
  exact ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2,
    hNew.1,hNew.2.1,hNew.2.2⟩

#print axioms closing_b537_original_zero_phase18_penultimate
end B537OriginalPhaseEighteenPenultimate
end UniformCapLeftTailDynamics
