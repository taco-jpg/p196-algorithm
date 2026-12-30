import P196.UniformCapLeftTailDynamics.RootEightB537ZeroResidualEightNineExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport

/-! Apply the exact8,9 residual obstruction in the original B537 scope.
Both original raw3/raw26 rows remain in the inherited cover.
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
open B537Q11ZeroOriginalTransport B537ZeroResidualEightNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalZeroEightNineExclusion

theorem closing_b537_original_zero_eight_nine_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hNext : ((Q 11).drop 10).take 2=[8,9]) : False := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hData := hOriginal.2.2.2
  exact b537_zero_residual_eight_nine_impossible
    ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
    hData.heads hData.tail_maps hNext

#print axioms closing_b537_original_zero_eight_nine_impossible
end B537OriginalZeroEightNineExclusion
end UniformCapLeftTailDynamics
