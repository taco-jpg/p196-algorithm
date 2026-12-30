import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! A same-word phase2/4/6 obstruction for the state2 residual.
The phase4 source keeps its unsuffixed state5. All complete scans,
literal source [10], and output borders [16], [10], [4] are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open LowZeroPositiveOuterTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoFourSixTwoEightExclusion

theorem phase2_two_phase4_base_seven_phase6_target_eight_impossible
    (E A L R : List Nat)
    (hE : bounded E) (hEImage : bounded (aligned E 0 0))
    (hEReverse : exitCarry E.reverse 0=1)
    (hEState : Terminal16State (E++[10]) 2)
    (hMap2 : paddedScan (aligned E 0 0) 1 0
      (4+exitCarry (aligned E 0 0).reverse 0) 8=A++[16])
    (hA : bounded A) (hAImage : bounded (aligned A 0 1))
    (hAReverse : exitCarry A.reverse 1=1)
    (hAState : Terminal16State A 5)
    (hMap4 : paddedScan (aligned A 0 1) 1 1
      (7+exitCarry (aligned A 0 1).reverse 1) 4=L++[10])
    (hL : bounded L) (hLImage : bounded (aligned L 1 1))
    (hLReverse : exitCarry L.reverse 1=1)
    (hMap6 : paddedScan (aligned L 1 1) 1 0
      (2+exitCarry (aligned L 1 1).reverse 0) 2=8::(R++[4])) :
    False := by
  have hFrame2 : AlignedPaddedState E (A++[16]) 0 0 0 5 8 1 :=
    { source_bounded := hE
      image_bounded := hEImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hEReverse
      source_reverse_bit := by decide
      scan := ⟨1,4+exitCarry (aligned E 0 0).reverse 0,
        by decide,by omega,hMap2⟩ }
  have hFrame4 : AlignedPaddedState A (L++[10]) 0 1 1 8 4 1 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAReverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry (aligned A 0 1).reverse 1,
        by decide,by omega,hMap4⟩ }
  have hFrame6 : AlignedPaddedState L (8::(R++[4])) 1 1 0 3 2 1 :=
    { source_bounded := hL
      image_bounded := hLImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hLReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned L 1 1).reverse 0,
        by decide,by omega,hMap6⟩ }
  obtain ⟨l,LT,s,k,hLWord,hl,hs,hk,hCell6,hAfter6⟩ :=
    aligned_padded_normal_step L (R++[4]) 1 1 0 3 2 1 5
      hFrame6 (by simp) (by decide) (by decide)
  have hLLo : 12≤l := by omega
  have hLHi : l≤16 := by omega
  have hLSum : 8+(l-8)=l := by omega
  have hLIncrementLo : 1≤l-8 := by omega
  have hLIncrementHi : l-8≤8 := by omega
  have hFrame4Cut :
      AlignedPaddedState A ((8+(l-8))::(LT++[10])) 0 1 1 8 4 1 := by
    simpa only [hLSum,hLWord,List.cons_append] using hFrame4
  obtain ⟨a,AT,u,k2,hAWord,ha,hu,hk2,hCell4,hAfter4⟩ :=
    aligned_padded_normal_step A (LT++[10]) 0 1 1 8 4 1 (l-8)
      hFrame4Cut (by simp) hLIncrementLo hLIncrementHi
  have hAUpper : a≤15 := by
    have hh := (terminal16_head_bounds A 5 hAState).2
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hALo : 12≤a := by omega
  have hAHi : a≤14 := by omega
  by_cases hA14 : a=14
  · have hMap14 : paddedScan (aligned E 0 0) 1 0
        (4+exitCarry (aligned E 0 0).reverse 0) 8=(4+10)::(AT++[16]) := by
      simpa only [hAWord,hA14,List.cons_append,Nat.reduceAdd] using hMap2
    exact low_zero_positive_source_outer_one_ten_impossible
      E (AT++[16]) 0 0 4 8 (by decide) (by decide) (by simp)
      hE hEImage hEReverse hMap14
  · have hASum : 5+(a-5)=a := by omega
    have hAIncrementLo : 1≤a-5 := by omega
    have hAIncrementHi : a-5≤8 := by omega
    have hFrame2Cut :
        AlignedPaddedState E ((5+(a-5))::(AT++[16])) 0 0 0 5 8 1 := by
      simpa only [hASum,hAWord,List.cons_append] using hFrame2
    obtain ⟨e,ET,v,k3,hEWord,he,hv,hk3,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step E (AT++[16]) 0 0 0 5 8 1 (a-5)
        hFrame2Cut (by simp) hAIncrementLo hAIncrementHi
    have hEUpper : e≤12 := by
      have hh := (terminal16_head_bounds (E++[10]) 2 hEState).2
      simpa only [hEWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    omega

#print axioms phase2_two_phase4_base_seven_phase6_target_eight_impossible
end B537PhaseTwoFourSixTwoEightExclusion
end UniformCapLeftTailDynamics
