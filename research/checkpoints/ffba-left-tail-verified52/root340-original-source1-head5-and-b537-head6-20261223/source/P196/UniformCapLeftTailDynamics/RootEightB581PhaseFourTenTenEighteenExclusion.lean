import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! The original phase4 terminal10 branch cannot emit10,10,18.
Every source, reflected inlet and final10 border remains explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
open LowZeroPositiveOuterTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourTenTenEighteenExclusion

theorem phase4_terminal_ten_ten_ten_eighteen_impossible
    (A R : List Nat)
    (hAState : Terminal16State A 10)
    (hAMap : AlignedPaddedState A (10::10::18::(R++[10])) 0 1 1 9 4 1)
    (hAExact : paddedScan (aligned A 0 1) 1 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=10::10::18::(R++[10])) :
    False := by
  obtain ⟨a,B,s,k,hAWord,ha,hs,hk,hACell,hBTail⟩ :=
    aligned_padded_normal_step A (10::18::(R++[10])) 0 1 1 9 4 1 1
      hAMap (by simp) (by decide) (by decide)
  have hCases : (a=10 ∧ s=1) ∨ (a=15 ∧ s=0) := by omega
  rcases hCases with ⟨hA,hS⟩ | ⟨hA,hS⟩
  · have hBState : Terminal16State B 0 :=
      terminal16_normal_step B 10 10
        (by simpa only [hAWord,hA] using hAState)
        (by decide) (by decide)
    have hBMap : AlignedPaddedState B (10::18::(R++[10])) 1 1 1 1 4 1 := by
      simpa only [hS] using hBTail
    obtain ⟨x,C,r,g,u,i,hBWord,hx,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
        hCImage,hCImageReverse,hBoundary,hCut⟩ :=
      aligned_padded_nine_step B (18::(R++[10])) 1 1 1 1 4 1
        hBMap (by simp)
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds B 0 hBState).2
      simpa only [hBWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    rcases hBoundary with ⟨hNine,_,_⟩ | hEighteen <;> omega
  · have hBMap : AlignedPaddedState B (10::18::(R++[10])) 1 1 1 1 4 0 := by
      simpa only [hS] using hBTail
    have hAForm : aligned A 0 1=10::aligned B 1 1 := by
      simp only [hAWord,hA,aligned_cons,hBMap.source_reverse,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hBImageBit : exitCarry (aligned B 1 1).reverse 1≤1 :=
      exit_bound (aligned B 1 1).reverse 1 (by decide)
        (fun z hz => hBMap.image_bounded z (List.mem_reverse.mp hz))
    have hBPad : (10+exitCarry (aligned B 1 1).reverse 1)%10=
        exitCarry (aligned B 1 1).reverse 1 := by omega
    have hBExact : paddedScan (aligned B 1 1) 1 1
        (exitCarry (aligned B 1 1).reverse 1) 4=10::18::(R++[10]) := by
      have hh := congrArg List.tail hAExact
      simpa only [hAForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hBPad] using hh
    obtain ⟨x,C,r,g,u,i,hBWord,hx,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
        hCImage,hCImageReverse,hBoundary,hCut⟩ :=
      aligned_padded_nine_step B (18::(R++[10])) 1 1 1 1 4 0
        hBMap (by simp)
    have hBForm : aligned B 1 1=g::aligned C ((x+1)/10) 1 := by
      rw [hBWord,aligned_cons,hCReverse,←hGDef]
    have hBImageReverse : exitCarry (aligned B 1 1).reverse 1=(g+u)/10 := by
      simp only [hBForm,List.reverse_cons,exit_append,exitCarry,hCImageReverse]
    have hHead : (g+1)%10+(g+u)/10=10 := by
      have hh := congrArg (fun Y : List Nat => Y.headD 0) hBExact
      simpa only [hBImageReverse,hBForm,padded_scan_cons,List.headD_cons] using hh
    have hValues : x=8 ∧ r=1 ∧ g=18 := by omega
    obtain ⟨hX,hR,hG⟩ := hValues
    have hCSourceOne : exitCarry C.reverse 1=1 := hCReverse.trans hR
    have hCImageZeroLow : bounded (aligned C 0 1) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageU : exitCarry (aligned C 0 1).reverse 1=u := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hBFormEighteen : aligned B 1 1=18::aligned C 0 1 := by
      simpa only [hX,hG,Nat.reduceAdd,Nat.reduceDiv] using hBForm
    have hCPad : (18+exitCarry (aligned C 0 1).reverse 1)%10=
        8+exitCarry (aligned C 0 1).reverse 1 := by
      rw [hCImageU]
      omega
    have hCExact : paddedScan (aligned C 0 1) 1 1
        (8+exitCarry (aligned C 0 1).reverse 1) 4=18::(R++[10]) := by
      have hh := congrArg List.tail hBExact
      simpa only [hBFormEighteen,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hCPad] using hh
    exact low_zero_positive_source_outer_one_ten_impossible C (R++[10]) 1 1 8 4
      (by decide) (by decide) (by simp) hC hCImageZeroLow hCSourceOne hCExact

#print axioms phase4_terminal_ten_ten_ten_eighteen_impossible
end B581PhaseFourTenTenEighteenExclusion
end UniformCapLeftTailDynamics
