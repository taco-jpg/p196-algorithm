import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Original H0/U4 SAME phase8/10 cut. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroFourFirstCut

theorem phase8_phase10_zero_four_first_cut
    (T A D : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hTHeads : T.headD 0=10 ∨ T.headD 0=11)
    (hAState : Terminal16State (A++[16,16]) 1)
    (hAMap : AlignedPaddedState A (4::(D++[10])) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=4::(D++[10])) :
    ∃ F C, T=10::F ∧ A=1::C ∧
      Terminal16State (F++[10]) 8 ∧
      AlignedPaddedState F (C++[16]) 1 0 0 0 8 0 ∧
      paddedScan (aligned F 1 0) 0 0
        (exitCarry (aligned F 1 0).reverse 0) 8=C++[16] ∧
      Terminal16State (C++[16,16]) 0 ∧
      AlignedPaddedState C (D++[10]) 0 1 1 3 4 1 ∧
      paddedScan (aligned C 0 1) 0 1
        (3+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
  obtain ⟨a,C,s,k,hAWord,ha,hs,hk,hCell,hCTail⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 0 3
      hAMap (by simp) (by decide) (by decide)
  have hACases : (a=1 ∧ s=1) ∨ (a=6 ∧ s=0) := by omega
  have hAValues : a=1 ∧ s=1 := by
    rcases hACases with hOne | ⟨hSix,hZero⟩
    · exact hOne
    · have hTMapSix : AlignedPaddedState T (6::(C++[16])) 0 0 0 1 8 1 := by
        simpa only [hAWord,hSix,List.cons_append] using hTMap
      obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
        aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 5
          hTMapSix (by simp) (by decide) (by decide)
      have hTValues : t=10 ∨ t=11 := by
        simpa only [hTWord,List.headD_cons] using hTHeads
      omega
  obtain ⟨hAOne,hSOne⟩ := hAValues
  have hCMap : AlignedPaddedState C (D++[10]) 0 1 1 3 4 1 := by
    simpa only [hSOne] using hCTail
  have hCState : Terminal16State (C++[16,16]) 0 :=
    terminal16_normal_step (C++[16,16]) 1 1
      (by simpa only [hAWord,hAOne,List.cons_append] using hAState)
      (by decide) (by decide)
  have hTNe : T≠[] := by
    intro hNil
    have hBad : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hTMap.source_reverse
    omega
  obtain ⟨t,F,hTWord⟩ : ∃ t F, T=t::F := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons t F => exact ⟨t,F,rfl⟩
  have hTValues : t=10 ∨ t=11 := by
    simpa only [hTWord,List.headD_cons] using hTHeads
  have hF : bounded F := fun z hz =>
    hTMap.source_bounded z (by rw [hTWord]; exact List.mem_cons_of_mem t hz)
  let r := exitCarry F.reverse 0
  have hr : r≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  let g := t%10+(t+r)%10
  let G := aligned F (t/10) 0
  have hTForm : aligned T 0 0=g::G := by
    simp only [hTWord,aligned_cons,Nat.add_zero,g,G,r]
  have hG : bounded G := fun z hz =>
    hTMap.image_bounded z (by rw [hTForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned T 0 0).reverse 0=(g+u)/10 := by
    simp only [hTForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(g+u)/10=1 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTExact
    simpa only [hImageReverse,hTForm,padded_scan_cons,hAWord,hAOne,
      List.cons_append,List.headD_cons] using hh
  have hGDef : g=t%10+(t+r)%10 := rfl
  have hValues : t=10 ∧ r=0 := by omega
  obtain ⟨hTTen,hRZero⟩ := hValues
  have hFReverse : exitCarry F.reverse 0=0 := hRZero
  have hFImage : bounded (aligned F 1 0) := by
    simpa only [G,hTTen,Nat.reduceDiv] using hG
  have hFState : Terminal16State (F++[10]) 8 :=
    terminal16_normal_step (F++[10]) 2 10
      (by simpa only [hTWord,hTTen,List.cons_append] using hTState)
      (by decide) (by decide)
  have hTNormal : aligned T 0 0=0::aligned F 1 0 := by
    simp only [hTWord,hTTen,aligned_cons,hFReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hFImageBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound (aligned F 1 0).reverse 0 (by decide)
      (fun z hz => hFImage z (List.mem_reverse.mp hz))
  have hFPad : (exitCarry (aligned F 1 0).reverse 0)%10=
      exitCarry (aligned F 1 0).reverse 0 := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (exitCarry (aligned F 1 0).reverse 0) 8=C++[16] := by
    have hh := congrArg List.tail hTExact
    simpa only [hTNormal,padded_scan_cons,List.tail_cons,hAWord,hAOne,
      List.cons_append,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,hFPad] using hh
  have hFMap : AlignedPaddedState F (C++[16]) 1 0 0 0 8 0 :=
    { source_bounded := hF
      image_bounded := hFImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hFReverse
      source_reverse_bit := by decide
      scan := ⟨0,exitCarry (aligned F 1 0).reverse 0,
        by decide,by omega,hFExact⟩ }
  have hANormal : aligned A 0 1=3::aligned C 0 1 := by
    simp only [hAWord,hAOne,aligned_cons,hCMap.source_reverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hCImageBit : exitCarry (aligned C 0 1).reverse 1≤1 :=
    exit_bound (aligned C 0 1).reverse 1 (by decide)
      (fun z hz => hCMap.image_bounded z (List.mem_reverse.mp hz))
  have hCPad : (3+exitCarry (aligned C 0 1).reverse 1)%10=
      3+exitCarry (aligned C 0 1).reverse 1 := by omega
  have hCExact : paddedScan (aligned C 0 1) 0 1
      (3+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
    have hh := congrArg List.tail hAExact
    simpa only [hANormal,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hCPad] using hh
  exact ⟨F,C,by simpa only [hTTen] using hTWord,
    by simpa only [hAOne] using hAWord,hFState,hFMap,hFExact,hCState,hCMap,hCExact⟩

#print axioms phase8_phase10_zero_four_first_cut
end B581Row107ZeroFourFirstCut
end UniformCapLeftTailDynamics
