import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! A same-word phase2/4/6 obstruction for the state0 residual.
All three complete scans and their literal [16], [10], [4] output
borders are retained. The original source state keeps [10].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightCarryBridge BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoFourSixZeroEightExclusion

theorem phase2_zero_phase4_base_eight_phase6_target_eight_impossible
    (E A L R : List Nat)
    (hE : bounded E) (hEImage : bounded (aligned E 0 0))
    (hEReverse : exitCarry E.reverse 0=1)
    (hEState : Terminal16State (E++[10]) 0)
    (hMap2 : paddedScan (aligned E 0 0) 1 0
      (exitCarry (aligned E 0 0).reverse 0) 8=A++[16])
    (hA : bounded A) (hAImage : bounded (aligned A 0 1))
    (hAReverse : exitCarry A.reverse 1=0)
    (hMap4 : paddedScan (aligned A 0 1) 0 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=L++[10])
    (hL : bounded L) (hLImage : bounded (aligned L 1 1))
    (hLReverse : exitCarry L.reverse 1=1)
    (hMap6 : paddedScan (aligned L 1 1) 1 0
      (2+exitCarry (aligned L 1 1).reverse 0) 2=8::(R++[4])) :
    False := by
  have hFrame2 : AlignedPaddedState E (A++[16]) 0 0 0 1 8 1 :=
    { source_bounded := hE
      image_bounded := hEImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hEReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry (aligned E 0 0).reverse 0,
        by decide,by omega,hMap2⟩ }
  have hFrame4 : AlignedPaddedState A (L++[10]) 0 1 1 8 4 0 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAReverse
      source_reverse_bit := by decide
      scan := ⟨0,8+exitCarry (aligned A 0 1).reverse 1,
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
      AlignedPaddedState A ((8+(l-8))::(LT++[10])) 0 1 1 8 4 0 := by
    simpa only [hLSum,hLWord,List.cons_append] using hFrame4
  obtain ⟨a,AT,u,k2,hAWord,ha,hu,hk2,hCell4,hAfter4⟩ :=
    aligned_padded_normal_step A (LT++[10]) 0 1 1 8 4 0 (l-8)
      hFrame4Cut (by simp) hLIncrementLo hLIncrementHi
  have hALo : 2≤a := by omega
  have hAHi : a≤8 := by omega
  have hASum : 1+(a-1)=a := by omega
  have hAIncrementLo : 1≤a-1 := by omega
  have hAIncrementHi : a-1≤8 := by omega
  have hFrame2Cut :
      AlignedPaddedState E ((1+(a-1))::(AT++[16])) 0 0 0 1 8 1 := by
    simpa only [hASum,hAWord,List.cons_append] using hFrame2
  obtain ⟨e,ET,v,k3,hEWord,he,hv,hk3,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step E (AT++[16]) 0 0 0 1 8 1 (a-1)
      hFrame2Cut (by simp) hAIncrementLo hAIncrementHi
  have hEUpper : e≤10 := by
    have hh := (terminal16_head_bounds (E++[10]) 0 hEState).2
    simpa only [hEWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have he10 : e=10 := by omega
  have hv1 : v=1 := by omega
  have hET : bounded ET := hAfter2.source_bounded
  have hETReverse0 : exitCarry ET.reverse 0=1 := by
    simpa only [hv1] using hAfter2.source_reverse
  have hExcess : Terminal16State ((0+10)::(ET++[10])) 0 := by
    simpa only [hEWord,he10,List.cons_append] using hEState
  have hMono := phase8_exit_mono ET.reverse 0 1 (by decide)
  have hETReverse1Bit : exitCarry ET.reverse 1≤1 :=
    exit_bound ET.reverse 1 (by decide)
      (fun z hz => hET z (List.mem_reverse.mp hz))
  have hETReverse1 : exitCarry ET.reverse 1=1 := by omega
  have hTailBound : bounded (ET++[10]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hET z hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      subst z
      decide
  have hTailReverse : exitCarry (ET++[10]).reverse 1=1 :=
    (terminal_ten_reverse_one ET).trans hETReverse1
  exact terminal16_excess_reverse_impossible (ET++[10]) 0
    hExcess hTailBound hTailReverse

#print axioms phase2_zero_phase4_base_eight_phase6_target_eight_impossible
end B537PhaseTwoFourSixZeroEightExclusion
end UniformCapLeftTailDynamics
