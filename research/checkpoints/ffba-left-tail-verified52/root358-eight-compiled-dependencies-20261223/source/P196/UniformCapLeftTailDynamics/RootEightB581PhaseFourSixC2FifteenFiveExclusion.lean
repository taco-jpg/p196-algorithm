import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The c2 ten-v15 phase4/phase6 records cannot have original residual head5.
The terminal witness on 2::V remains literal. The accepted normal-cell
interface forces the SAME K to start5, while the exact phase4 pad is at
least6. The accepted scan4 head bound includes an empty image as well.
Both complete maps and their original suffixes remain in the interface.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSixC2FifteenFiveExclusion

theorem phase4_phase6_c2_fifteen_first_five_impossible
    (V K R : List Nat)
    (hVState : Terminal16State (2::V) 3)
    (hVData : AlignedPaddedState V (K++[10]) 0 1 1 6 4 1)
    (hVMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=
      K++[10])
    (hKState : Terminal16State (K++[10,13]) 6)
    (hKData : AlignedPaddedState K (5::(R++[4])) 1 1 0 2 2 0)
    (hKMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 0) 2=
      5::(R++[4])) :
    False := by
  obtain ⟨x,T,s,k,hKWord,hx,hs,hk,hScalar,hTailData⟩ :=
    aligned_padded_normal_step K (R++[4]) 1 1 0 2 2 0 3
      (by simpa only [Nat.reduceAdd] using hKData)
      (by simp) (by decide) (by decide)
  have hLower := (terminal16_head_bounds (K++[10,13]) 6 hKState).1
  have hxLower : 6≤x+1 := by
    simpa only [hKWord,List.cons_append,List.headD_cons] using hLower
  have hValues : x=5 ∧ s=1 ∧ k=1 := by omega
  have hKFive : K=5::T := by
    simpa only [hValues.1] using hKWord
  have hTailReverse : exitCarry T.reverse 1=1 :=
    hTailData.source_reverse.trans hValues.2.1
  have hPadLower := (scan4_head_bounds
    (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 1
    (6+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1)
    (by decide)).1
  have hImpossible :
      6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1≤5 := by
    simpa only [hVMap,hKFive,List.cons_append,List.headD_cons] using hPadLower
  omega

#print axioms phase4_phase6_c2_fifteen_first_five_impossible
end B581PhaseFourSixC2FifteenFiveExclusion
end UniformCapLeftTailDynamics
