import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The c6 ten-v17 phase6 branch cannot emit the original first residual10.
The complete source[10,13] and target[4] boundaries remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixC6SeventeenTenExclusion

theorem phase6_c6_ten_seventeen_target_ten_impossible
    (K R : List Nat)
    (hState : Terminal16State (K++[10,13]) 8)
    (hMap : AlignedPaddedState K (10::(R++[4])) 1 1 0 6 2 0) : False := by
  obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step K (R++[4]) 1 1 0 6 2 0 4
      hMap (by simp) (by decide) (by decide)
  have hLower : 8≤x+1 := by
    have hh := (terminal16_head_bounds (K++[10,13]) 8 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  omega

#print axioms phase6_c6_ten_seventeen_target_ten_impossible
end B581PhaseSixC6SeventeenTenExclusion
end UniformCapLeftTailDynamics
