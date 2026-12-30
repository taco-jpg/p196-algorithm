import P196.UniformCapLeftTailDynamics.RootEightPhaseTenInletZeroStateZeroPrefix
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveOneHeadExclusion

/-! A coupled phase10/phase12 restriction on the Q9 state-zero residual.
Output head3 forces source head5: the alternative source head0 is excluded
through the complete inlet-zero rigidity and the actual row107 target ports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseTenInletZeroStateZeroPrefix
open B581Row107PhaseTwelveOneHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q9ThreeSourceFive

theorem q9_state_zero_target_three_source_five
    (H U R : List Nat) (hH : bounded H)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned H 0 1))
    (hTerminal : Terminal16State (H++[16,16]) 0)
    (hReverse : exitCarry H.reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1) 4=
      (3::U)++[10])
    (hUState : Terminal16State (U++[10,13]) 1)
    (hPhase12 : AlignedPaddedState U (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R)
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0=1) :
    ∃ V, H=5::V ∧ Terminal16State (V++[16,16]) 5 ∧
      AlignedPaddedState V (U++[10]) 0 1 1 1 4 0 := by
  have hU10 : U++[10]≠[] := by
    intro hn
    have hh := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hStart : AlignedPaddedState H (3::(U++[10])) 0 1 1 2 4 0 :=
    { source_bounded := hH
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1,
        by decide,by omega,by simpa only [List.cons_append] using hMap⟩ }
  obtain ⟨x,V,s,k,hShape,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step H (U++[10]) 0 1 1 2 4 0 1
      hStart hU10 (by decide) (by decide)
  have hCases : (x=0 ∧ s=1) ∨ (x=5 ∧ s=0) := by omega
  rcases hCases with ⟨hxZero,hsOne⟩ | ⟨hxFive,hsZero⟩
  · have hVReverse : exitCarry V.reverse 1=1 := by
      simpa only [hsOne] using hNext.source_reverse
    have hStateZero : Terminal16State (0::(V++[16,16])) 0 := by
      simpa only [hShape,hxZero,List.cons_append] using hTerminal
    have hVState : Terminal16State (V++[16,16]) 0 :=
      terminal16_normal_step (V++[16,16]) 0 0 hStateZero (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
    have hG : bounded G := hNext.image_bounded
    have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hDiv : (1+exitCarry G.reverse 1)/10=0 := by omega
    have hMod : (1+exitCarry G.reverse 1)%10=1+exitCarry G.reverse 1 := by omega
    have hAligned :
        N152CarrySeparation.NeutralRunInverse.aligned H 0 1=1::G := by
      simp only [hShape,hxZero,aligned_cons,hVReverse,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hScan :
        3::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=3::(U++[10]) := by
      simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,hDiv,hMod,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        List.cons_append] using hMap
    have hVMap : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=U++[10] :=
      (List.cons.inj hScan).2
    obtain ⟨A,D,hVword,hUword,hAReverse,hNextMap⟩ :=
      complete_state_zero_inlet_zero_prefix V U 1 (by decide)
        hNext.source_bounded hG hVState hVReverse hPhase12.source_reverse hVMap
    exact False.elim (phase12_source_one_row107_impossible D R
      (by simpa only [hUword] using hUState)
      (by simpa only [hUword] using hPhase12)
      hR hRImage hRState hRReverse hRImageReverse)
  · have hStateFive : Terminal16State (5::(V++[16,16])) 0 := by
      simpa only [hShape,hxFive,List.cons_append] using hTerminal
    have hVState : Terminal16State (V++[16,16]) 5 :=
      terminal16_normal_step (V++[16,16]) 0 5 hStateFive (by decide) (by decide)
    exact ⟨V,by simpa only [hxFive] using hShape,hVState,
      by simpa only [hsZero] using hNext⟩

end B581Row107Q9ThreeSourceFive
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107Q9ThreeSourceFive.q9_state_zero_target_three_source_five
