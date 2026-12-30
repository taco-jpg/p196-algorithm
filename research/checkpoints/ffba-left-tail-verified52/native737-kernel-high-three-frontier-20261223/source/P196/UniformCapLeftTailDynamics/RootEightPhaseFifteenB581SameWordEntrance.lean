import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenEighteenB581ForwardSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! Attach the B581 phase16/18 refinement to the SAME original whole parent.
The canonical B/Q17/Q19 words, both complete maps and both residual ports
are retained. The original parent parameter n is independent of the
nine-cell cut. This is not an unconditional B581 exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenPrefix PhaseEighteenPrefix
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB581SameWordEntrance

theorem closing_b581_phase16_phase18_sources
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
      B581PhaseSixteenEighteenData B (Q 17) (Q 19) := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B := hState.1
  have hBState : Terminal16State B 4 := by
    rcases hState with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hBState,_⟩
    exact hBState
  have h16Trace : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  have h19Trace : PhaseNineteenHeadTrace Q
      (N152CarrySeparation.NeutralRunInverse.aligned
        (phase16Prefix (N152CarrySeparation.NeutralRunInverse.aligned B 1 1)) 1 1) :=
    hTrace.2.2.1
  have h18Trace := h19Trace.1
  rcases h16Trace with ⟨hB,_,_,_,_,hD,_,h17,hE,_,_,_,_,_,_⟩
  rcases h18Trace with ⟨hGE,_,_,_,h18,_⟩
  have hEactual : bounded (Q 17) := by
    simpa only [h17] using hE
  have hGEactual : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) := by
    simpa only [←h17] using hGE
  have h16raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      Q 17 := by
    simpa only [phase16Prefix,paddedScan] using h17.symm
  have h18raw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1).reverse 0) 2=
      Q 19++[4] := by
    simpa only [phase18Prefix,paddedScan,←h17] using h18
  exact ⟨hWhole,hTrace,b581_complete_phase16_phase18_sources
    B (Q 17) (Q 19) hB hEactual hD hGEactual hBState hB9 h16raw h18raw⟩

#print axioms closing_b581_phase16_phase18_sources
end PhaseFifteenB581SameWordEntrance
end UniformCapLeftTailDynamics
