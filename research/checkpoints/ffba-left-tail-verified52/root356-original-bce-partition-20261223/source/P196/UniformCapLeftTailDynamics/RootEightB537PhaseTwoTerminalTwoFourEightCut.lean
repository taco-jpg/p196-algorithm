import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Third-cell restriction for the state2 branch of the exact phase2
target8,8 cut. The following target4/8 forces4 and source10.
The literal source [10] border and complete remaining map are retained.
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
namespace B537PhaseTwoTerminalTwoFourEightCut

theorem phase2_terminal_two_target_four_eight_cut
    (X R : List Nat) (d : Nat) (hd : d=4 ∨ d=8) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 2)
    (hMap : paddedScan (aligned X 0 0) 1 0
      (2+exitCarry (aligned X 0 0).reverse 0) 8=d::R) :
    d=4 ∧ ∃ A, X=10::A ∧ bounded A ∧ bounded (aligned A 1 0) ∧
      exitCarry A.reverse 0=1 ∧ Terminal16State (A++[10]) 8 ∧
      AlignedPaddedState A R 1 0 0 1 8 1 ∧
      paddedScan (aligned A 1 0) 0 0
        (1+exitCarry (aligned A 1 0).reverse 0) 8=R := by
  have hStart : AlignedPaddedState X (d::R) 0 0 0 3 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hd with hd4|hd8
  · subst d
    obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 0 0 3 8 1 1
        hStart hR (by decide) (by decide)
    have hUpper : x≤12 := by
      have hh := (terminal16_head_bounds (X++[10]) 2 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hx10 : x=10 := by omega
    have hs1 : s=1 := by omega
    have hAr : exitCarry A.reverse 0=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hTen : Terminal16State (10::(A++[10])) 2 := by
      simpa only [hShape,hx10,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 8 :=
      terminal16_normal_step (A++[10]) 2 10 hTen (by decide) (by decide)
    let G := aligned A 1 0
    have hG : bounded G := hAfter.image_bounded
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hWord : X=10::A := by simpa only [hx10] using hShape
    have hAlign : aligned X 0 0=1::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 4::paddedScan G 0 0
        (1+exitCarry G.reverse 0) 8=4::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨rfl,A,hWord,hAfter.source_bounded,hG,hAr,hAState,
      by simpa only [hs1] using hAfter,(List.cons.inj hFull).2⟩
  · subst d
    obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 0 0 3 8 1 5
        hStart hR (by decide) (by decide)
    have hUpper : x≤12 := by
      have hh := (terminal16_head_bounds (X++[10]) 2 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hx12 : x=12 := by omega
    have hs1 : s=1 := by omega
    have hA : bounded A := hAfter.source_bounded
    have hAr0 : exitCarry A.reverse 0=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hExcess : Terminal16State ((2+10)::(A++[10])) 2 := by
      simpa only [hShape,hx12,List.cons_append] using hTerminal
    have hMono := phase8_exit_mono A.reverse 0 1 (by decide)
    have hAr1Bit : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hAr1 : exitCarry A.reverse 1=1 := by omega
    have hTailBound : bounded (A++[10]) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hA z hz
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        subst z
        decide
    have hTailReverse : exitCarry (A++[10]).reverse 1=1 :=
      (terminal_ten_reverse_one A).trans hAr1
    exact False.elim (terminal16_excess_reverse_impossible (A++[10]) 2
      hExcess hTailBound hTailReverse)

#print axioms phase2_terminal_two_target_four_eight_cut
end B537PhaseTwoTerminalTwoFourEightCut
end UniformCapLeftTailDynamics
