import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveSixHeadTransport
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete coupled two/five source-six obstruction. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseTwelveSixHeadTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveSixHeadExclusion

theorem phase10_state_six_phase12_source_six_row107_impossible
    (V D R : List Nat)
    (hVState : Terminal16State (V++[16,16]) 6)
    (hPhase10 : AlignedPaddedState V ((6::D)++[10]) 1 1 1 1 4 1)
    (hSourceState : Terminal16State ((6::D)++[10,13]) 1)
    (hPhase12 : AlignedPaddedState (6::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) : False := by
  obtain ⟨J,hDSeven,hJState,hJMap⟩ :=
    phase12_source_six_row107_transport D R hSourceState hPhase12
      hR hRImage hRState hRReverse hRImageReverse
  have hNonempty : ∀ Z : List Nat, Z++[10]≠[] := by
    intro Z hNil
    have h := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  have hMapSix : AlignedPaddedState V (6::(D++[10])) 1 1 1 1 4 1 := by
    simpa only [List.cons_append] using hPhase10
  obtain ⟨x,T,s,k,hVword,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step V (D++[10]) 1 1 1 1 4 1 5
      hMapSix (hNonempty D) (by decide) (by decide)
  have hCases : (x=12 ∧ s=0) ∨ (x=16 ∧ s=1) := by omega
  rcases hCases with ⟨hxTwelve,hsZero⟩ | ⟨hxSixteen,hsOne⟩
  · have hTwelveState : Terminal16State (12::(T++[16,16])) 6 := by
      simpa only [hVword,hxTwelve,List.cons_append] using hVState
    have hTState : Terminal16State (T++[16,16]) 6 :=
      terminal16_normal_step (T++[16,16]) 6 12 hTwelveState (by decide) (by decide)
    have hTMap : AlignedPaddedState T (7::(J++[10])) 1 1 1 5 4 0 := by
      simpa only [hsZero,hDSeven,List.cons_append] using hNext
    obtain ⟨z,W,t,m,hTword,hz,ht,hm,hSecond,hFinal⟩ :=
      aligned_padded_normal_step T (J++[10]) 1 1 1 5 4 0 2
        hTMap (hNonempty J) (by decide) (by decide)
    have hLower : 6≤z+1 := by
      have h := (terminal16_head_bounds (T++[16,16]) 6 hTState).1
      simpa only [hTword,List.cons_append,List.headD_cons] using h
    have hzFive : z=5 := by omega
    have htZero : t=0 := by omega
    have hDeficit : Terminal16State (5::(W++[16,16])) 6 := by
      simpa only [hTword,hzFive,List.cons_append] using hTState
    have hWReverse : exitCarry (W++[16,16]).reverse 1=0 := by
      rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
      simpa only [htZero] using hFinal.source_reverse
    exact terminal16_deficit_reverse_zero_impossible
      (W++[16,16]) 6 (by decide) hDeficit hWReverse
  · have hExcess : Terminal16State ((6+10)::(T++[16,16])) 6 := by
      simpa only [hVword,hxSixteen,List.cons_append,Nat.reduceAdd] using hVState
    have hTBound : bounded (T++[16,16]) := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hNext.source_bounded z hz
      · have hzSixteen : z=16 := by
          simpa only [List.mem_cons,List.mem_singleton,or_self] using hz
        rw [hzSixteen]
        decide
    have hTReverse : exitCarry (T++[16,16]).reverse 1=1 := by
      rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
      simpa only [hsOne] using hNext.source_reverse
    exact terminal16_excess_reverse_impossible
      (T++[16,16]) 6 hExcess hTBound hTReverse

#print axioms phase10_state_six_phase12_source_six_row107_impossible
end B581Q9TwoFiveSixHeadExclusion
end UniformCapLeftTailDynamics
