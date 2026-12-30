import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The old H0/U6 complete phase8/phase10 maps force source heads10 and2.
Their SAME earlier phase6 map has two complete remaining target10 cuts.
No caller word, carry or terminal border is replaced.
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
namespace B581Row107ZeroSixCut

theorem phase8_phase10_zero_six_complete_cut
    (T A D : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hAState : Terminal16State (A++[16,16]) 1)
    (hAMap : AlignedPaddedState A (6::(D++[10])) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=6::(D++[10])) :
    ∃ F C, T=10::F ∧ A=2::C ∧
      Terminal16State (F++[10]) 8 ∧
      AlignedPaddedState F (C++[16]) 1 0 0 1 8 1 ∧
      paddedScan (aligned F 1 0) 0 0
        (1+exitCarry (aligned F 1 0).reverse 0) 8=C++[16] ∧
      Terminal16State (C++[16,16]) 1 ∧
      AlignedPaddedState C (D++[10]) 0 1 1 5 4 1 ∧
      paddedScan (aligned C 0 1) 0 1
        (5+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
  obtain ⟨a,C,s,k,hAWord,ha,hs,hk,hACell,hCTail⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 0 5
      hAMap (by simp) (by decide) (by decide)
  have hAValues : a=2 ∧ s=1 := by
    have hCases : (a=2 ∧ s=1) ∨ (a=7 ∧ s=0) := by omega
    rcases hCases with hGood | ⟨hSeven,_⟩
    · exact hGood
    · have hTMapSeven : AlignedPaddedState T (7::(C++[16])) 0 0 0 1 8 1 := by
        simpa only [hAWord,hSeven,List.cons_append] using hTMap
      obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
        aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 6
          hTMapSeven (by simp) (by decide) (by decide)
      have hTUpper : t≤12 := by
        have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
        simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      omega
  obtain ⟨hATwo,hSOne⟩ := hAValues
  have hCMap : AlignedPaddedState C (D++[10]) 0 1 1 5 4 1 := by
    simpa only [hSOne] using hCTail
  have hCState : Terminal16State (C++[16,16]) 1 :=
    terminal16_normal_step (C++[16,16]) 1 2
      (by simpa only [hAWord,hATwo,List.cons_append] using hAState)
      (by decide) (by decide)
  have hTMapTwo : AlignedPaddedState T (2::(C++[16])) 0 0 0 1 8 1 := by
    simpa only [hAWord,hATwo,List.cons_append] using hTMap
  obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
    aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 1
      hTMapTwo (by simp) (by decide) (by decide)
  have hTUpper : t≤12 := by
    have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hTValues : t=10 ∧ r=1 := by omega
  obtain ⟨hTTen,hROne⟩ := hTValues
  have hFMap : AlignedPaddedState F (C++[16]) 1 0 0 1 8 1 := by
    simpa only [hROne] using hFTail
  have hFState : Terminal16State (F++[10]) 8 :=
    terminal16_normal_step (F++[10]) 2 10
      (by simpa only [hTWord,hTTen,List.cons_append] using hTState)
      (by decide) (by decide)
  have hTForm : aligned T 0 0=1::aligned F 1 0 := by
    simp only [hTWord,hTTen,aligned_cons,hFMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hFImageBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound (aligned F 1 0).reverse 0 (by decide)
      (fun z hz => hFMap.image_bounded z (List.mem_reverse.mp hz))
  have hFPad : (1+exitCarry (aligned F 1 0).reverse 0)%10=
      1+exitCarry (aligned F 1 0).reverse 0 := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (1+exitCarry (aligned F 1 0).reverse 0) 8=C++[16] := by
    have hh := congrArg List.tail hTExact
    simpa only [hTForm,padded_scan_cons,hAWord,hATwo,List.cons_append,
      List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hFPad] using hh
  have hAForm : aligned A 0 1=5::aligned C 0 1 := by
    simp only [hAWord,hATwo,aligned_cons,hCMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCImageBit : exitCarry (aligned C 0 1).reverse 1≤1 :=
    exit_bound (aligned C 0 1).reverse 1 (by decide)
      (fun z hz => hCMap.image_bounded z (List.mem_reverse.mp hz))
  have hCPad : (5+exitCarry (aligned C 0 1).reverse 1)%10=
      5+exitCarry (aligned C 0 1).reverse 1 := by omega
  have hCExact : paddedScan (aligned C 0 1) 0 1
      (5+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
    have hh := congrArg List.tail hAExact
    simpa only [hAForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hCPad] using hh
  exact ⟨F,C,by simpa only [hTTen] using hTWord,
    by simpa only [hATwo] using hAWord,hFState,hFMap,hFExact,
    hCState,hCMap,hCExact⟩

theorem phase6_terminal_nine_target_ten_complete_cut
    (Y F : List Nat) (hF : F≠[])
    (hYState : Terminal16State (Y++[10,13]) 9)
    (hYMap : AlignedPaddedState Y (10::F) 1 1 0 2 2 1)
    (hYExact : paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=10::F) :
    ∃ y Z s k, Y=y::Z ∧
      ((y=13 ∧ s=1 ∧ k=0) ∨ (y=18 ∧ s=0 ∧ k=1)) ∧
      Terminal16State (Z++[10,13]) (y-9) ∧
      AlignedPaddedState Z F 1 1 0 8 2 s ∧
      paddedScan (aligned Z 1 1) k 0
        (8-k+exitCarry (aligned Z 1 1).reverse 0) 2=F := by
  obtain ⟨y,Z,s,k,hYWord,hy,hs,hk,hCell,hZMap⟩ :=
    aligned_padded_normal_step Y F 1 1 0 2 2 1 8
      hYMap hF (by decide) (by decide)
  have hValues : (y=13 ∧ s=1 ∧ k=0) ∨ (y=18 ∧ s=0 ∧ k=1) := by omega
  have hyLower : 9≤y := by omega
  have hyUpper : y≤18 := by omega
  have hyDiv : (y+1)/10=1 := by omega
  have hZState : Terminal16State (Z++[10,13]) (y-9) :=
    terminal16_normal_step (Z++[10,13]) 9 y
      (by simpa only [hYWord,List.cons_append] using hYState)
      hyLower (by omega)
  let g := (y+1)%10+(y+s)%10
  have hGDef : g=(y+1)%10+(y+s)%10 := rfl
  have hYForm : aligned Y 1 1=g::aligned Z 1 1 := by
    simp only [hYWord,aligned_cons,hZMap.source_reverse,hyDiv,g]
  let u := exitCarry (aligned Z 1 1).reverse 0
  have hu : u≤1 := exit_bound (aligned Z 1 1).reverse 0 (by decide)
    (fun z hz => hZMap.image_bounded z (List.mem_reverse.mp hz))
  have hGForward : g/10=k := by omega
  have hPad : (g+u)%10=8-k+u := by omega
  have hZExact : paddedScan (aligned Z 1 1) k 0
      (8-k+exitCarry (aligned Z 1 1).reverse 0) 2=F := by
    have hh := congrArg List.tail hYExact
    simpa only [hYForm,padded_scan_cons,List.tail_cons,Nat.add_zero,
      hGForward,hPad,u] using hh
  exact ⟨y,Z,s,k,hYWord,hValues,hZState,hZMap,hZExact⟩

#print axioms phase8_phase10_zero_six_complete_cut
#print axioms phase6_terminal_nine_target_ten_complete_cut
end B581Row107ZeroSixCut
end UniformCapLeftTailDynamics
