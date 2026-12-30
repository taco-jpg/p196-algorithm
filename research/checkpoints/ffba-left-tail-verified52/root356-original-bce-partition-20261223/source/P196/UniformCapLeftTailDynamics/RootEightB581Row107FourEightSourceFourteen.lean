import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The existing Q9 head4 / following Q11 head8 arm forces the SAME
phase8 source head14 through two original complete normal cells.
No terminal state is inferred after that excess14 marker.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourEightSourceFourteen

theorem phase8_phase10_four_eight_source_fourteen
    (T A D : List Nat)
    (hTState : Terminal16State (T++[10]) 4)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 5 8 1)
    (hAState : Terminal16State (A++[16,16]) 5)
    (hAMap : AlignedPaddedState A (8::(D++[10])) 0 1 1 1 4 1) :
    ∃ F E, T=14::F ∧ A=13::E := by
  obtain ⟨a,E,s,k,hAWord,ha,hs,hk,hACell,hATail⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 1 7
      hAMap (by simp) (by decide) (by decide)
  have hAUpper : a≤15 := by
    have hh := (terminal16_head_bounds (A++[16,16]) 5 hAState).2
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hAValue : a=13 := by omega
  have hTMapFixed : AlignedPaddedState T (13::(E++[16])) 0 0 0 5 8 1 := by
    simpa only [hAWord,hAValue,List.cons_append] using hTMap
  obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hTTail⟩ :=
    aligned_padded_normal_step T (E++[16]) 0 0 0 5 8 1 8
      hTMapFixed (by simp) (by decide) (by decide)
  have hTUpper : t≤14 := by
    have hh := (terminal16_head_bounds (T++[10]) 4 hTState).2
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hTValue : t=14 := by omega
  exact ⟨F,E,by simpa only [hTValue] using hTWord,
    by simpa only [hAValue] using hAWord⟩

#print axioms phase8_phase10_four_eight_source_fourteen
end B581Row107FourEightSourceFourteen
end UniformCapLeftTailDynamics
