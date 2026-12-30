import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightRawThreeFirstSix
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightRawThreeLastThree

/-! The actual extended phase8 source cannot produce the raw3 Q9
nine-cell prefix, at any suffix length. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537PhaseEightRawThreeFirstSix B537PhaseEightRawThreeLastThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightRawThreeExclusion

theorem phase8_raw_three_q9_nine_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      15::13::10::10::10::8::14::6::8::R) : False := by
  obtain ⟨A,_,hA,hAImage,hAr,hATerminal,hAMap⟩ :=
    phase8_raw_three_first_six X (14::6::8::R)
      (by intro hz; cases hz) hX hImage hReverse hTerminal hMap
  exact phase8_raw_three_fourteen_six_eight_impossible A R hR
    hA hAImage hAr hATerminal hAMap

#print axioms phase8_raw_three_q9_nine_impossible
end B537PhaseEightRawThreeExclusion
end UniformCapLeftTailDynamics
