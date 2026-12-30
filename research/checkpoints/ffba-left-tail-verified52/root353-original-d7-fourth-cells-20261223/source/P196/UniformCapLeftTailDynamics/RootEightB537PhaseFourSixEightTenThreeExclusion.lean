import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourEightTenThree
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! The complete phase4 and phase6 maps exclude the raw26 source
tail[8,10,3] when the same phase8 cut forces next Q7 coefficient11 or16.
Only the actual nonempty literal[10] boundary is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537PhaseFourEightTenThree AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseFourSixEightTenThreeExclusion

theorem phase4_phase6_eight_ten_three_impossible
    (T A R : List Nat) (d : Nat) (hd : d=11 ∨ d=16) (hR : R≠[])
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1))
    (hTr : exitCarry T.reverse 1=0)
    (hTTerminal : Terminal16State T 3)
    (hMap4 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1) 4=
      8::10::3::(A++[10]))
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hAr : exitCarry A.reverse 1=0)
    (hATerminal : Terminal16State (A++[10,13]) 0)
    (hMap6 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=d::R) :
    False := by
  have hStart : AlignedPaddedState A (d::R) 0 1 0 7 2 0 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAr
      source_reverse_bit := by decide
      scan := ⟨0,7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
        by decide,by omega,hMap6⟩ }
  have hNext : ∃ x L, A=x::L ∧ 0<x := by
    rcases hd with hd11 | hd16
    · have hState : AlignedPaddedState A (11::R) 0 1 0 7 2 0 := by
        simpa only [hd11] using hStart
      obtain ⟨x,L,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
        aligned_padded_normal_step A R 0 1 0 7 2 0 4
          hState hR (by decide) (by decide)
      exact ⟨x,L,hShape,by omega⟩
    · have hState : AlignedPaddedState A (16::R) 0 1 0 7 2 0 := by
        simpa only [hd16] using hStart
      obtain ⟨x,L,s,g,u,i,hShape,hx,hs,hg,hu,hi,hL,hLr,hSource,
          hCell,hLImage,hImagePort,hForms,hCut⟩ :=
        aligned_padded_nine_step A R 0 1 0 7 2 0 hState hR
      have hxPos : 0<x := by
        rcases hForms with ⟨hg9,_,_⟩ | hg18 <;> omega
      exact ⟨x,L,hShape,hxPos⟩
  obtain ⟨x,L,hShape,hxPos⟩ := hNext
  have hTarget : 8::10::3::(A++[10])=8::10::3::x::(L++[10]) := by
    rw [hShape]
    rfl
  have hRest : L++[10]≠[] := by
    intro he
    have hLength := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hxZero := phase4_eight_ten_three_next_zero
    T (L++[10]) x hRest hT hTImage hTr hTTerminal (hMap4.trans hTarget)
  omega

#print axioms phase4_phase6_eight_ten_three_impossible
end B537PhaseFourSixEightTenThreeExclusion
end UniformCapLeftTailDynamics
