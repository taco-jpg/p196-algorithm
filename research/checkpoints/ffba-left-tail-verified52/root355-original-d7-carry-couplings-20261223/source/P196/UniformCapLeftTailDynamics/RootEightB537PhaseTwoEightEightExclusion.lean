import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Exclude the original phase2 state5 residual at target8,8.
The source retains its literal [10] border. The existing monotonic
carry bridge is reused unchanged and remains a pending dependency.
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
namespace B537PhaseTwoEightEightExclusion

theorem phase2_state_five_target_eight_eight_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 5)
    (hMap : paddedScan (aligned X 1 0) 0 0
      (3+exitCarry (aligned X 1 0).reverse 0) 8=8::8::R) : False := by
  have hStart : AlignedPaddedState X (8::8::R) 1 0 0 3 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,3+exitCarry (aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (8::R) 1 0 0 3 8 0 5
      hStart (by simp) (by decide) (by decide)
  have hLower : 5≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10]) 5 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have hxSix : x=6 := by omega
  have hsOne : s=1 := by omega
  have hSix : Terminal16State (6::(A++[10])) 5 := by
    simpa only [hShape,hxSix,List.cons_append] using hTerminal
  have hAState : Terminal16State (A++[10]) 1 :=
    terminal16_normal_step (A++[10]) 5 6 hSix (by decide) (by decide)
  have hAFrame : AlignedPaddedState A (8::R) 0 0 0 5 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,k2,hAWord,ha,ht,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A R 0 0 0 5 8 1 3
      hAFrame hR (by decide) (by decide)
  have hUpper : a≤11 := by
    have hh := (terminal16_head_bounds (A++[10]) 1 hAState).2
    simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have haEleven : a=11 := by omega
  have htOne : t=1 := by omega
  have hD : bounded D := hAfter2.source_bounded
  have hDReverseZeroInlet : exitCarry D.reverse 0=1 := by
    simpa only [htOne] using hAfter2.source_reverse
  have hExcess : Terminal16State ((1+10)::(D++[10])) 1 := by
    simpa only [hAWord,haEleven,List.cons_append] using hAState
  have hMono := phase8_exit_mono D.reverse 0 1 (by decide)
  have hOneBit : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  have hDReverseOneInlet : exitCarry D.reverse 1=1 := by omega
  have hTailBound : bounded (D++[10]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact hD z hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      subst z
      decide
  have hTailReverse : exitCarry (D++[10]).reverse 1=1 :=
    (terminal_ten_reverse_one D).trans hDReverseOneInlet
  exact terminal16_excess_reverse_impossible (D++[10]) 1
    hExcess hTailBound hTailReverse

#print axioms phase2_state_five_target_eight_eight_impossible
end B537PhaseTwoEightEightExclusion
end UniformCapLeftTailDynamics
