import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightTenthCell
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightSharedFirstNine

/-! The remaining four complete phase8 cells after the forced six-cell
source prefix. Both source2/source6 alternatives, and both source10/source15
continuations of the latter, are handled before the final zero-output claim.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightCarryBridge B581Row107PhaseEightTenthCell
open B581Row107PhaseEightSharedFirstNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightLastFour

theorem phase8_two_one_last_four
    (T H : List Nat)
    (hState : Terminal16State (T++[10]) 0)
    (hMap : AlignedPaddedState T (6::5::2::1::(H++[16])) 0 0 0 2 8 0) :
    ∃ Y, H=0::Y := by
  have hShared : PhaseEightSharedNineData T (1::(H++[16])) :=
    phase8_shared_first_nine T (1::(H++[16])) (by simp) hState hMap
  unfold PhaseEightSharedNineData at hShared
  rcases hShared with ⟨C,hWord,hCState,hMC,hExact⟩ | ⟨C,hWord,hCState,hMC,hExact⟩
  · exact phase8_state_two_tenth_one_forces_zero C H
      hMC.source_bounded hMC.image_bounded hCState hMC.source_reverse hExact
  · exact False.elim (phase8_low_one_zero_inlet_one_impossible C H
      hMC.source_bounded hMC.image_bounded hMC.source_reverse hExact)

end B581Row107PhaseEightLastFour
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightLastFour.phase8_two_one_last_four
