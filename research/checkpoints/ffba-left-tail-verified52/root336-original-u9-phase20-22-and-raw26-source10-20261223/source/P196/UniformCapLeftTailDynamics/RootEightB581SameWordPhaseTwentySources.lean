import P196.UniformCapLeftTailDynamics.RootEightB581SameWordSourceImageBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyPhysical

/-! Export the original SAME phase20 trace, complete map and forward ports.
These are projections of the existing whole/B581 entrance, without an
additional source, image, width or occurrence premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseFifteenB581SameWordEntrance
open B581SameWordSourceImageBounds PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581SameWordPhaseTwentySources

structure B581WholePhaseTwentySources (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : B581WholeSourceImageBounds Q B
  trace : PhaseTwentyTwentyThreeTrace Q (aligned (Q 19) 1 0)
  source_forward : exitCarry (Q 19) 1=0
  image_bounded : bounded (aligned (Q 19) 1 0)
  target_bounded : bounded (Q 21)
  phase20_map : paddedScan (aligned (Q 19) 1 0) 0 0
    (exitCarry (aligned (Q 19) 1 0).reverse 0) 8=(Q 21)++[16]
  target_forward : exitCarry (Q 21) 0=1

theorem closing_b581_whole_phase20_sources
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix) :
    ClosingOpeningWholeState Q B n ∧ B581WholePhaseTwentySources Q B := by
  have hBounds := closing_b581_whole_source_image_bounds Q B n hWhole hB9
  have hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B :=
    (closing_b581_phase16_phase18_sources Q B n hWhole hB9).2.1
  have h18 := hTrace.2.2.1.1
  have h20 : PhaseTwentyTwentyThreeTrace Q (aligned (Q 19) 1 0) :=
    hTrace.2.2.1.2.1
  have hSourceForward : exitCarry (Q 19) 1=0 := h18.2.2.2.2.2.2.1
  have hMap : paddedScan (aligned (Q 19) 1 0) 0 0
      (exitCarry (aligned (Q 19) 1 0).reverse 0) 8=(Q 21)++[16] := by
    simpa only [PhaseTwentyPrefix.phase20Prefix,paddedScan,Nat.zero_add]
      using h20.2.2.2.1
  exact ⟨hBounds.1,
    { earlier := hBounds.2
      trace := h20
      source_forward := hSourceForward
      image_bounded := h20.1
      target_bounded := h20.2.2.1
      phase20_map := hMap
      target_forward := h20.2.2.2.2.2.1 }⟩

#print axioms closing_b581_whole_phase20_sources
end B581SameWordPhaseTwentySources
end UniformCapLeftTailDynamics
