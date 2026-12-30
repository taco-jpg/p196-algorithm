import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFirstSix
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightLastFour

/-! Complete phase8 consequence of the exact Q9 two/one prefix.
The source terminal suffix is [10], the output suffix is [16], and the
source and aligned-image reverse ports remain independently specified.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightFirstSix B581Row107PhaseEightLastFour
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightTwoOne

theorem phase8_q9_two_one_forces_zero
    (V H : List Nat)
    (hV : bounded V)
    (hImage : bounded (aligned V 0 0))
    (hState : Terminal16State (V++[10]) 7)
    (hReverse : exitCarry V.reverse 0=1)
    (hMap : paddedScan (aligned V 0 0) 1 0
      (7+exitCarry (aligned V 0 0).reverse 0) 8=
      [11,4,7,13,14,9,6,5,2,1]++(H++[16])) :
    ∃ Y, H=0::Y := by
  have hAligned : AlignedPaddedState V
      (11::4::7::13::14::9::6::5::2::1::(H++[16])) 0 0 0 8 8 1 :=
    { source_bounded := hV
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry (aligned V 0 0).reverse 0,by decide,
        by omega,by simpa only [List.cons_append,List.nil_append] using hMap⟩ }
  obtain ⟨T,hSource,hTailState,hTailMap⟩ :=
    phase8_two_one_first_six V H hState hAligned
  exact phase8_two_one_last_four T H hTailState hTailMap

end B581Row107PhaseEightTwoOne
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightTwoOne.phase8_q9_two_one_forces_zero
