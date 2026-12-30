import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSixC2FifteenFiveCut

/-! The original c2 fifteen-w5 target 5,5,6 is impossible.
The shared complete-cut theorem retains the literal deficit on 6::W.
Only the SAME phase6 tail T is used here: its terminal-zero upper bound
contradicts the accepted normal increment4 equation at target6.
No deficit-step supplier or extra nonempty/carry premise is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFourSixC2FifteenFiveCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSixC2FifteenFiveSixExclusion

theorem phase4_phase6_c2_fifteen_five_six_impossible
    (V K R : List Nat)
    (hVState : Terminal16State V 7)
    (hVData : AlignedPaddedState V (K++[10]) 1 1 1 1 4 0)
    (hVMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
      K++[10])
    (hKState : Terminal16State (K++[10,13]) 1)
    (hKData : AlignedPaddedState K (5::5::6::(R++[4])) 0 1 0 2 2 0)
    (hKMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=
      5::5::6::(R++[4])) :
    False := by
  obtain ⟨W,T,hVWord,hKWord,hLiteralV,hWData,hWMap,hFiveState,hTState,hTData,hTMap⟩ :=
    phase4_phase6_c2_fifteen_five_complete_cut V K R 6
      hVState hVData hVMap hKState hKData hKMap
  have hSuffixNonempty : R++[4]≠[] := by
    intro h
    have hLength := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨x,L,s,k,hTWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step T (R++[4]) 0 1 0 2 2 1 4
      (by simpa only [Nat.reduceAdd] using hTData)
      hSuffixNonempty (by decide) (by decide)
  have hUpper := (terminal16_head_bounds (T++[10,13]) 0 hTState).2
  have hxUpper : x≤10 := by
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.zero_add] using hUpper
  omega

#print axioms phase4_phase6_c2_fifteen_five_six_impossible
end B581PhaseFourSixC2FifteenFiveSixExclusion
end UniformCapLeftTailDynamics
