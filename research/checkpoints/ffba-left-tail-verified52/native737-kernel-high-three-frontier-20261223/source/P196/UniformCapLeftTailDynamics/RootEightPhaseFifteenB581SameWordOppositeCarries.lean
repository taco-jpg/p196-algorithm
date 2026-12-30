import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenB581ResidualOppositeCarries
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenB581SameWordEntrance

/-! Direct phase16 residual complementarity on the SAME original Q/B/n.
The earlier complete phase16/18 data and original whole parent are retained.
No phase24 entrance or additional minimum-length premise is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix
open ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources
open PhaseFifteenB581SameWordEntrance
open PhaseSixteenB581ResidualOppositeCarries
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFifteenB581SameWordOppositeCarries

theorem closing_b581_phase16_opposite_carries
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFifteenNineteenHeadTrace Q (Q 13) B ∧
      B581PhaseSixteenOppositeData B (Q 17) (Q 19) := by
  obtain ⟨hWholeAgain,hTrace,hEarlier⟩ :=
    closing_b581_phase16_phase18_sources Q B n hWhole hB9
  have h16Trace : PhaseSixteenEighteenTrace Q B := hTrace.2.1
  rcases h16Trace with ⟨_,_,_,_,_,_,_,h17,hE,_,_,_,_,_,_⟩
  have hEactual : bounded (Q 17) := by
    simpa only [h17] using hE
  exact ⟨hWholeAgain,hTrace,
    b581_complete_phase16_opposite_carries B (Q 17) (Q 19)
      hEactual hB9 hEarlier⟩

#print axioms closing_b581_phase16_opposite_carries
end PhaseFifteenB581SameWordOppositeCarries
end UniformCapLeftTailDynamics
