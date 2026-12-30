import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete phase10 continuation from the original deficit7-at8 marker.
The [16,16] source border and [10] output border are retained.
The prior deficit-step supplier remains pending.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTenSevenTwelveNineCut

def PhaseTenSevenTwelveNineResidual (C R : List Nat) : Prop :=
  ∃ D, C=12::11::D ∧ bounded D ∧ bounded (aligned D 1 1) ∧
    exitCarry D.reverse 1=1 ∧ Terminal16State (D++[16,16]) 9 ∧
    AlignedPaddedState D (R++[10]) 1 1 1 4 4 1 ∧
    paddedScan (aligned D 1 1) 0 1
      (4+exitCarry (aligned D 1 1).reverse 1) 4=R++[10]

theorem phase10_deficit_seven_twelve_nine_complete_cut
    (C R : List Nat) (hC : bounded C)
    (hImage : bounded (aligned C 0 1))
    (hReverse : exitCarry C.reverse 1=1)
    (hTerminal : Terminal16State (7::(C++[16,16])) 8)
    (hMap : paddedScan (aligned C 0 1) 1 1
      (6+exitCarry (aligned C 0 1).reverse 1) 4=12::9::(R++[10])) :
    PhaseTenSevenTwelveNineResidual C R := by
  have hCState : Terminal16State (C++[16,16]) 10 :=
    terminal16_deficit_step (C++[16,16]) 8 (by decide) hTerminal
  have hStart : AlignedPaddedState C (12::9::(R++[10])) 0 1 1 7 4 1 :=
    { source_bounded := hC
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,6+exitCarry (aligned C 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hCWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step C (9::(R++[10])) 0 1 1 7 4 1 5
      hStart (by simp) (by decide) (by decide)
  have hCases : (x=12 ∧ s=1) ∨ (x=17 ∧ s=0) := by omega
  rcases hCases with ⟨hx12,hs1⟩ | ⟨hx17,hs0⟩
  · have hC12 : C=12::A := by simpa only [hx12] using hCWord
    have hAReverse : exitCarry A.reverse 1=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hTwelveState : Terminal16State (12::(A++[16,16])) 10 := by
      simpa only [hC12,List.cons_append] using hCState
    have hAState : Terminal16State (A++[16,16]) 2 :=
      terminal16_normal_step (A++[16,16]) 10 12 hTwelveState
        (by decide) (by decide)
    have hFrameA : AlignedPaddedState A (9::(R++[10])) 1 1 1 5 4 1 := by
      simpa only [hs1] using hAfter
    obtain ⟨a,D,v,j,hAWord,ha,hv,hj,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (R++[10]) 1 1 1 5 4 1 4
        hFrameA (by simp) (by decide) (by decide)
    have hAUpper : a≤12 := by
      have hh := (terminal16_head_bounds (A++[16,16]) 2 hAState).2
      simpa only [hAWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have ha11 : a=11 := by omega
    have hv1 : v=1 := by omega
    have hA11 : A=11::D := by simpa only [ha11] using hAWord
    have hDFrame : AlignedPaddedState D (R++[10]) 1 1 1 4 4 1 := by
      simpa only [hv1] using hAfter2
    have hD : bounded D := hDFrame.source_bounded
    have hDImage : bounded (aligned D 1 1) := hDFrame.image_bounded
    have hDReverse : exitCarry D.reverse 1=1 := hDFrame.source_reverse
    have hElevenState : Terminal16State (11::(D++[16,16])) 2 := by
      simpa only [hA11,List.cons_append] using hAState
    have hDState : Terminal16State (D++[16,16]) 9 :=
      terminal16_normal_step (D++[16,16]) 2 11 hElevenState
        (by decide) (by decide)
    let G := aligned D 1 1
    have hG : bounded G := hDImage
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hAlignA : aligned A 1 1=4::G := by
      simp only [hA11,aligned_cons,hDReverse,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hAlignC : aligned C 0 1=5::4::G := by
      simp only [hC12,aligned_cons,hAReverse,hAlignA,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFourReverse : exitCarry (4::G).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (4+u)/10=0
      omega
    have hWholeReverse : exitCarry (5::4::G).reverse 1=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (5+(4+u)/10)/10=0
      omega
    have hMod : (4+u)%10=4+u := by omega
    have hFull : 12::9::paddedScan G 0 1 (4+u) 4=12::9::(R++[10]) := by
      have hh := hMap
      rw [hAlignC,hWholeReverse] at hh
      simpa only [padded_scan_cons,hFourReverse,u,hMod,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
    have hRest : paddedScan G 0 1 (4+u) 4=R++[10] :=
      (List.cons.inj (List.cons.inj hFull).2).2
    refine ⟨D,?_,hD,hDImage,hDReverse,hDState,hDFrame,hRest⟩
    simpa only [hA11] using hC12
  · have hC17 : C=17::A := by simpa only [hx17] using hCWord
    have hSeventeenState : Terminal16State (17::(A++[16,16])) 10 := by
      simpa only [hC17,List.cons_append] using hCState
    have hAState : Terminal16State (A++[16,16]) 7 :=
      terminal16_normal_step (A++[16,16]) 10 17 hSeventeenState
        (by decide) (by decide)
    have hFrameA : AlignedPaddedState A (9::(R++[10])) 1 1 1 5 4 0 := by
      simpa only [hs0] using hAfter
    obtain ⟨a,D,v,j,hAWord,ha,hv,hj,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (R++[10]) 1 1 1 5 4 0 4
        hFrameA (by simp) (by decide) (by decide)
    have hALower : 7≤a+1 := by
      have hh := (terminal16_head_bounds (A++[16,16]) 7 hAState).1
      simpa only [hAWord,List.cons_append,List.headD_cons] using hh
    have ha6 : a=6 := by omega
    have hv0 : v=0 := by omega
    have hDReverse : exitCarry D.reverse 1=0 := by
      simpa only [hv0] using hAfter2.source_reverse
    have hDeficit : Terminal16State ((7-1)::(D++[16,16])) 7 := by
      simpa only [hAWord,ha6,List.cons_append] using hAState
    have hPaddedReverse : exitCarry (D++[16,16]).reverse 1=0 :=
      (terminal_sixteen_sixteen_reverse_one D).trans hDReverse
    exact False.elim (terminal16_deficit_reverse_zero_impossible
      (D++[16,16]) 7 (by decide) hDeficit hPaddedReverse)

#print axioms phase10_deficit_seven_twelve_nine_complete_cut
end B537PhaseTenSevenTwelveNineCut
end UniformCapLeftTailDynamics
