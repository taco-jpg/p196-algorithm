import P196.UniformCapLeftTailDynamics.RootEightB581SameWordSourceImageBounds

/-! Add the SAME phase18 source-image bound to the original whole/B581 bounds.
The source of this bound is the original PhaseEighteenTwentyTrace; the
phase16 equality identifies its complete source with the actual Q17 word.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseFifteenB581SameWordEntrance
open B581SameWordSourceImageBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581SameWordPhaseEighteenImageBounds

theorem closing_b581_whole_phase18_image_bounds
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B581WholeSourceImageBounds Q B ∧ bounded (aligned (Q 17) 1 1) := by
  have hBounds := closing_b581_whole_source_image_bounds Q B n hWhole hB9
  have hTrace : PhaseFifteenNineteenHeadTrace Q (Q 13) B :=
    (closing_b581_phase16_phase18_sources Q B n hWhole hB9).2.1
  have h18Trace := hTrace.2.2.1.1
  have hImage := h18Trace.1
  have h16Trace : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  rcases h16Trace with ⟨_,_,_,_,_,_,_,h17,_⟩
  have hQ17Image : bounded (aligned (Q 17) 1 1) := by
    simpa only [←h17] using hImage
  exact ⟨hBounds.1,hBounds.2,hQ17Image⟩

#print axioms closing_b581_whole_phase18_image_bounds
end B581SameWordPhaseEighteenImageBounds
end UniformCapLeftTailDynamics
