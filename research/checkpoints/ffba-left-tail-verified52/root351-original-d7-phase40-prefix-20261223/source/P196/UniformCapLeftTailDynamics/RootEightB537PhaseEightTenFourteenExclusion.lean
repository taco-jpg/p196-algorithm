import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTenSevenTwelveNineCut
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightNineTwelveElevenExclusion

/-! SAME phase8/10 maps exclude the phase8 following14 residual.
The phase8 source may be the original physical tail appended with [4];
its [10] state border is not removed. Both output borders are literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537PhaseTenSevenTwelveNineCut B537PhaseEightNineTwelveElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightTenFourteenExclusion

theorem phase8_nine_phase10_deficit_seven_impossible
    (A C R : List Nat)
    (hA : bounded A) (hAImage : bounded (aligned A 1 0))
    (hAReverse : exitCarry A.reverse 0=1)
    (hAImageReverse : exitCarry (aligned A 1 0).reverse 0=0)
    (hAState : Terminal16State (A++[10]) 9)
    (hMap8 : paddedScan (aligned A 1 0) 1 0 9 8=C++[16])
    (hC : bounded C) (hCImage : bounded (aligned C 0 1))
    (hCReverse : exitCarry C.reverse 1=1)
    (hCState : Terminal16State (7::(C++[16,16])) 8)
    (hMap10 : paddedScan (aligned C 0 1) 1 1
      (6+exitCarry (aligned C 0 1).reverse 1) 4=12::9::(R++[10])) :
    False := by
  obtain ⟨D,hCWord,hD,hDImage,hDReverse,hDState,hDFrame,hRest⟩ :=
    phase10_deficit_seven_twelve_nine_complete_cut C R
      hC hCImage hCReverse hCState hMap10
  have hTarget : paddedScan (aligned A 1 0) 1 0 9 8=12::11::(D++[16]) := by
    simpa only [hCWord,List.cons_append] using hMap8
  exact phase8_state_nine_zero_image_twelve_eleven_impossible A D
    hA hAImage hAReverse hAImageReverse hAState hTarget

#print axioms phase8_nine_phase10_deficit_seven_impossible
end B537PhaseEightTenFourteenExclusion
end UniformCapLeftTailDynamics
