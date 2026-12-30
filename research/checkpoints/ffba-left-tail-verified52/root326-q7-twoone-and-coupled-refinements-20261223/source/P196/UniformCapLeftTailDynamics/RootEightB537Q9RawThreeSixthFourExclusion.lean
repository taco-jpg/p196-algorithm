import P196.UniformCapLeftTailDynamics.RootEightB537Q9ZeroImageSeventeenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixth

/-! Eliminate the sixth4 arm of the complete raw3 alternatives.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open B537Q9RawThreeSixth B537Q9ZeroImageSeventeenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixthFourExclusion

def RawThreeSixthEight (X R : List Nat) : Prop :=
  ∃ A, X=8::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
    exitCarry A.reverse 1=1 ∧ Terminal16State (A++[16,16]) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
      1 1 (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
      17::12::11::(R++[10])

theorem complete_raw_three_sixth_eight
    (X R : List Nat) (hCases : RawThreeSixthCases X R) :
    RawThreeSixthEight X R := by
  obtain ⟨A,hA,hImage,hCases⟩ := hCases
  rcases hCases with
    ⟨_,hReverse,hTerminal,hImageReverse,hMap⟩ |
      ⟨hEight,hReverse,hTerminal,hMap⟩
  · have hR : R++[10]≠[] := by
      intro hz
      have hLength := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hLength
      omega
    exact False.elim (terminal_zero_zero_image_seventeen_impossible
      A (R++[10]) hR hA hImage hReverse hImageReverse hTerminal hMap)
  · exact ⟨A,hEight,hA,hImage,hReverse,hTerminal,hMap⟩

#print axioms complete_raw_three_sixth_eight
end B537Q9RawThreeSixthFourExclusion
end UniformCapLeftTailDynamics
