import P196.UniformCapLeftTailDynamics.RootEightPhaseSixThreeTwoThreeFiveExclusion

/-! Direct consumer of the common phase6 first-three cover's3,2,3 arm.
Its next source5 is forced by the accepted normal cell and terminal
lower bound, then the complete3,2,3,5 tail exclusion applies.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseSixThreeTwoThreeFiveExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixThreeTwoThreeBranchExclusion

theorem phase6_three_two_three_branch_impossible
    (X R : List Nat) (c : Nat) (hc : 2≤c)
    (hState : Terminal16State (X++[10,13]) 3)
    (hMap : AlignedPaddedState X (7::8::8::1::c::(R++[4])) 0 1 0 6 2 0) :
    False := by
  obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (8::8::1::c::(R++[4])) 0 1 0 6 2 0 1
      hMap (by intro hn; cases hn) (by decide) (by decide)
  have hLower : 3≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 3 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hxFive : x=5 := by omega
  have hsZero : s=0 := by omega
  have hTState : Terminal16State (T++[10,13]) 2 :=
    terminal16_normal_step (T++[10,13]) 3 5
      (by simpa only [hWord,hxFive,List.cons_append] using hState)
      (by decide) (by decide)
  have hTMap : AlignedPaddedState T (8::8::1::c::(R++[4])) 0 1 0 1 2 0 := by
    simpa only [hsZero] using hNext
  exact phase6_terminal_two_eight_eight_one_large_impossible T R c hc hTState hTMap

end PhaseSixThreeTwoThreeBranchExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseSixThreeTwoThreeBranchExclusion.phase6_three_two_three_branch_impossible
