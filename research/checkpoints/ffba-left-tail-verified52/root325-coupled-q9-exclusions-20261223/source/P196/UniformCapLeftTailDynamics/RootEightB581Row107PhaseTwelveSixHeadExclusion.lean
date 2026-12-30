import P196.UniformCapLeftTailDynamics.RootEightPhaseTenStateThreePositiveTargetObstruction
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixHeadTransport
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenB581Row107Residual
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The next Q11 head6 obstruction in the Q9 [...,2,1] / Q11 head3 arm.
Both complete maps use the SAME source/target tails. The original terminal
suffixes and both row107 reverse ports remain attached.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseFourteenB581Row107Residual
open PhaseTenStateThreePositiveTargetObstruction
open B581Row107PhaseTwelveSixHeadTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseTwelveSixHeadExclusion

theorem phase10_state_five_phase12_source_six_row107_impossible
    (V D R : List Nat)
    (hVState : Terminal16State (V++[16,16]) 5)
    (hPhase10 : AlignedPaddedState V ((6::D)++[10]) 0 1 1 1 4 0)
    (hSourceState : Terminal16State ((6::D)++[10,13]) 1)
    (hPhase12 : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1) :
    False := by
  obtain ⟨J,hDSeven,hJState,hJMap⟩ :=
    phase12_source_six_row107_transport D R hSourceState hPhase12
      hR hRImage hRState hRReverse hRImageReverse
  have hJReverse : exitCarry J.reverse 1=1 := hJMap.source_reverse
  have hNonempty : ∀ (Z : List Nat) (t : Nat), Z++[t]≠[] := by
    intro Z t hz
    have hh := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hPhase10Six :
      AlignedPaddedState V (6::(D++[10])) 0 1 1 1 4 0 := by
    simpa only [List.cons_append] using hPhase10
  obtain ⟨v0,V1,a0,k0,hVword,hv0,ha0,hk0,hVCell,hVNext⟩ :=
    aligned_padded_normal_step V (D++[10]) 0 1 1 1 4 0 5
      hPhase10Six (hNonempty D 10) (by decide) (by decide)
  have hvLower : 5≤v0+1 := by
    have hh := (terminal16_head_bounds (V++[16,16]) 5 hVState).1
    simpa only [hVword,List.cons_append,List.headD_cons] using hh
  have hvSeven : v0=7 := by omega
  have haZero : a0=0 := by omega
  have hVSevenState : Terminal16State (7::(V1++[16,16])) 5 := by
    simpa only [hVword,hvSeven,List.cons_append] using hVState
  have hV1State : Terminal16State (V1++[16,16]) 2 :=
    terminal16_normal_step (V1++[16,16]) 5 7 hVSevenState (by decide) (by decide)
  have hV1Map : AlignedPaddedState V1 (7::(J++[10])) 0 1 1 5 4 0 := by
    simpa only [haZero,hDSeven,List.cons_append] using hVNext
  obtain ⟨v1,V2,a1,k1,hV1word,hv1,ha1,hk1,hV1Cell,hV1Next⟩ :=
    aligned_padded_normal_step V1 (J++[10]) 0 1 1 5 4 0 2
      hV1Map (hNonempty J 10) (by decide) (by decide)
  have hCases : (v1=1 ∧ a1=0) ∨ (v1=5 ∧ a1=1) := by omega
  rcases hCases with ⟨hvOne,haZero⟩ | ⟨hvFive,haOne⟩
  · have hDeficit : Terminal16State (1::(V2++[16,16])) 2 := by
      simpa only [hV1word,hvOne,List.cons_append] using hV1State
    have hTailReverse : exitCarry (V2++[16,16]).reverse 1=0 := by
      rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
      simpa only [haZero] using hV1Next.source_reverse
    exact terminal16_deficit_reverse_zero_impossible
      (V2++[16,16]) 2 (by decide) hDeficit hTailReverse
  · have hV2Reverse : exitCarry V2.reverse 1=1 := by
      simpa only [haOne] using hV1Next.source_reverse
    have hVFiveState : Terminal16State (5::(V2++[16,16])) 2 := by
      simpa only [hV1word,hvFive,List.cons_append] using hV1State
    have hV2State : Terminal16State (V2++[16,16]) 3 :=
      terminal16_normal_step (V2++[16,16]) 2 5 hVFiveState (by decide) (by decide)
    let H := N152CarrySeparation.NeutralRunInverse.aligned V2 0 1
    have hH : bounded H := hV1Next.image_bounded
    have hHBit : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
      (fun z hz => hH z (List.mem_reverse.mp hz))
    have hV1Aligned :
        N152CarrySeparation.NeutralRunInverse.aligned V1 0 1=11::H := by
      simp only [hV1word,hvFive,aligned_cons,hV2Reverse,H,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    obtain ⟨i1,p1,hi1,hBalance1,hScan1⟩ := hV1Map.scan
    have hDiv1 : (11+i1)/10=1 := by omega
    have hMod1 : (11+exitCarry H.reverse 1)%10=1+exitCarry H.reverse 1 := by omega
    have hV2Map : paddedScan H 1 1 (1+exitCarry H.reverse 1) 4=J++[10] := by
      have hh := congrArg List.tail hScan1
      simpa only [hV1Aligned,padded_scan_cons,List.tail_cons,hDiv1,hMod1] using hh
    exact state_three_inlet_one_base_one_positive_target_impossible V2 J
      hV1Next.source_bounded hJMap.source_bounded hH hV2State
      hV2Reverse hJReverse hV2Map

end B581Row107PhaseTwelveSixHeadExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTwelveSixHeadExclusion.phase10_state_five_phase12_source_six_row107_impossible
