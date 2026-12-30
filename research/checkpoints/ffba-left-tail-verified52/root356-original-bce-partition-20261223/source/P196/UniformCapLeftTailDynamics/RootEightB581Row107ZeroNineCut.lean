import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete old H0/U9 transport and its SAME phase6 correlation.
The fixed source/target borders and every original inlet stay explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroNineCut

theorem phase8_phase10_zero_nine_complete_cut
    (T A D : List Nat)
    (hTState : Terminal16State (T++[10]) 2)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 1 8 1)
    (hTExact : paddedScan (aligned T 0 0) 1 0
      (exitCarry (aligned T 0 0).reverse 0) 8=A++[16])
    (hAState : Terminal16State (A++[16,16]) 1)
    (hAMap : AlignedPaddedState A (9::(D++[10])) 0 1 1 1 4 0)
    (hAExact : paddedScan (aligned A 0 1) 0 1
      (1+exitCarry (aligned A 0 1).reverse 1) 4=9::(D++[10]))
    (hDReverse : exitCarry D.reverse 1=0) :
    ∃ F E J, T=11::F ∧ A=4::5::E ∧ D=9::J ∧
      Terminal16State (F++[10]) 9 ∧
      AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1 ∧
      paddedScan (aligned F 1 0) 0 0
        (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]) ∧
      Terminal16State (E++[16,16]) 2 ∧
      AlignedPaddedState E (J++[10]) 0 1 1 1 4 0 ∧
      paddedScan (aligned E 0 1) 1 1
        (exitCarry (aligned E 0 1).reverse 1) 4=J++[10] ∧
      exitCarry J.reverse 1=0 ∧
      (F.headD 0=10 ∨ F.headD 0=15) := by
  obtain ⟨a,C,s,k,hAWord,ha,hs,hk,hACell,hCTail⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 0 8
      hAMap (by simp) (by decide) (by decide)
  have hAValues : a=4 ∧ s=0 := by
    have hCases : (a=4 ∧ s=0) ∨ (a=8 ∧ s=1) := by omega
    rcases hCases with hGood | ⟨hEight,_⟩
    · exact hGood
    · have hTMapEight : AlignedPaddedState T (8::(C++[16])) 0 0 0 1 8 1 := by
        simpa only [hAWord,hEight,List.cons_append] using hTMap
      obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
        aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 7
          hTMapEight (by simp) (by decide) (by decide)
      have hTUpper : t≤12 := by
        have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
        simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      omega
  obtain ⟨hAFour,hSZero⟩ := hAValues
  have hCMap : AlignedPaddedState C (D++[10]) 0 1 1 8 4 0 := by
    simpa only [hSZero] using hCTail
  have hCState : Terminal16State (C++[16,16]) 3 :=
    terminal16_normal_step (C++[16,16]) 1 4
      (by simpa only [hAWord,hAFour,List.cons_append] using hAState)
      (by decide) (by decide)
  have hTMapFour : AlignedPaddedState T (4::(C++[16])) 0 0 0 1 8 1 := by
    simpa only [hAWord,hAFour,List.cons_append] using hTMap
  obtain ⟨t,F,r,j,hTWord,ht,hr,hj,hTCell,hFTail⟩ :=
    aligned_padded_normal_step T (C++[16]) 0 0 0 1 8 1 3
      hTMapFour (by simp) (by decide) (by decide)
  have hTUpper : t≤12 := by
    have hh := (terminal16_head_bounds (T++[10]) 2 hTState).2
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hTValues : t=11 ∧ r=1 := by omega
  obtain ⟨hTEleven,hROne⟩ := hTValues
  have hFMap : AlignedPaddedState F (C++[16]) 1 0 0 3 8 1 := by
    simpa only [hROne] using hFTail
  have hFState : Terminal16State (F++[10]) 9 :=
    terminal16_normal_step (F++[10]) 2 11
      (by simpa only [hTWord,hTEleven,List.cons_append] using hTState)
      (by decide) (by decide)
  have hTForm : aligned T 0 0=3::aligned F 1 0 := by
    simp only [hTWord,hTEleven,aligned_cons,hFMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hFImageBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound (aligned F 1 0).reverse 0 (by decide)
      (fun z hz => hFMap.image_bounded z (List.mem_reverse.mp hz))
  have hFPad : (3+exitCarry (aligned F 1 0).reverse 0)%10=
      3+exitCarry (aligned F 1 0).reverse 0 := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=C++[16] := by
    have hh := congrArg List.tail hTExact
    simpa only [hTForm,padded_scan_cons,hAWord,hAFour,List.cons_append,
      List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hFPad] using hh
  have hAForm : aligned A 0 1=8::aligned C 0 1 := by
    simp only [hAWord,hAFour,aligned_cons,hCMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hCImageBit : exitCarry (aligned C 0 1).reverse 1≤1 :=
    exit_bound (aligned C 0 1).reverse 1 (by decide)
      (fun z hz => hCMap.image_bounded z (List.mem_reverse.mp hz))
  have hCPad : (8+exitCarry (aligned C 0 1).reverse 1)%10=
      8+exitCarry (aligned C 0 1).reverse 1 := by omega
  have hCExact : paddedScan (aligned C 0 1) 0 1
      (8+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] := by
    have hh := congrArg List.tail hAExact
    simpa only [hAForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hCPad] using hh
  have hCNe : C≠[] := by
    intro hn
    have hh := hCMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨c,E,hCWord⟩ : ∃ c E, C=c::E := by
    cases C with
    | nil => exact False.elim (hCNe rfl)
    | cons c E => exact ⟨c,E,rfl⟩
  have hcLower : 3≤c+1 := by
    have hh := (terminal16_head_bounds (C++[16,16]) 3 hCState).1
    simpa only [hCWord,List.cons_append,List.headD_cons] using hh
  have hE : bounded E := fun z hz => hCMap.source_bounded z
    (by rw [hCWord]; exact List.mem_cons_of_mem c hz)
  let e := exitCarry E.reverse 1
  have he : e≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  have hSource : (c+e)/10=0 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,e] using hCMap.source_reverse
  let g := c%10+(c+e)%10
  let G := aligned E (c/10) 1
  have hCForm : aligned C 0 1=g::G := by
    simp only [hCWord,aligned_cons,Nat.add_zero,g,G,e]
  have hG : bounded G := fun z hz => hCMap.image_bounded z
    (by rw [hCForm]; exact List.mem_cons_of_mem g hz)
  let v := exitCarry G.reverse 1
  have hv : v≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hDNe : D≠[] := by
    intro hn
    have hh := hDReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨d,J,hDWord⟩ : ∃ d J, D=d::J := by
    cases D with
    | nil => exact False.elim (hDNe rfl)
    | cons d J => exact ⟨d,J,rfl⟩
  have hdUpper : d≤9 := by
    have hh : (d+exitCarry J.reverse 1)/10=0 := by
      simpa only [hDWord,List.reverse_cons,exit_append,exitCarry] using hDReverse
    omega
  have hHead : g%10+(8+(g+v)/10)=d := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) hCExact
    simpa only [hCForm,padded_scan_cons,hDWord,List.cons_append,
      List.headD_cons,List.reverse_cons,exit_append,exitCarry,Nat.add_zero,v] using hh
  have hGDef : g=c%10+(c+e)%10 := rfl
  have hValues : c=5 ∧ e=0 ∧ d=9 := by omega
  obtain ⟨hCFive,hEZero,hDNine⟩ := hValues
  have hEReverse : exitCarry E.reverse 1=0 := hEZero
  have hCFormTen : aligned C 0 1=10::aligned E 0 1 := by
    simp only [hCWord,hCFive,aligned_cons,hEReverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hEImage : bounded (aligned E 0 1) := fun z hz => hCMap.image_bounded z
    (by rw [hCFormTen]; exact List.mem_cons_of_mem 10 hz)
  have hEImageBit : exitCarry (aligned E 0 1).reverse 1≤1 :=
    exit_bound (aligned E 0 1).reverse 1 (by decide)
      (fun z hz => hEImage z (List.mem_reverse.mp hz))
  have hEPad : (10+exitCarry (aligned E 0 1).reverse 1)%10=
      exitCarry (aligned E 0 1).reverse 1 := by omega
  have hEExact : paddedScan (aligned E 0 1) 1 1
      (exitCarry (aligned E 0 1).reverse 1) 4=J++[10] := by
    have hh := congrArg List.tail hCExact
    simpa only [hCFormTen,padded_scan_cons,hDWord,hDNine,List.cons_append,
      List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hEPad] using hh
  have hEMap : AlignedPaddedState E (J++[10]) 0 1 1 1 4 0 :=
    { source_bounded := hE
      image_bounded := hEImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hEReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry (aligned E 0 1).reverse 1,
        by decide,by omega,hEExact⟩ }
  have hEState : Terminal16State (E++[16,16]) 2 :=
    terminal16_normal_step (E++[16,16]) 3 5
      (by simpa only [hCWord,hCFive,List.cons_append] using hCState)
      (by decide) (by decide)
  have hJReverse : exitCarry J.reverse 1=0 := by
    have hh : (9+exitCarry J.reverse 1)/10=0 := by
      simpa only [hDWord,hDNine,List.reverse_cons,exit_append,exitCarry] using hDReverse
    omega
  have hFMapFive : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1 := by
    simpa only [hCWord,hCFive,List.cons_append] using hFMap
  have hFExactFive : paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]) := by
    simpa only [hCWord,hCFive,List.cons_append] using hFExact
  obtain ⟨f,V,q,m,hFWord,hf,hq,hm,hFCell,hVTail⟩ :=
    aligned_padded_normal_step F (E++[16]) 1 0 0 3 8 1 2
      hFMapFive (by simp) (by decide) (by decide)
  have hFHeads : F.headD 0=10 ∨ F.headD 0=15 := by
    have hHeads : f=10 ∨ f=15 := by omega
    simpa only [hFWord,List.headD_cons] using hHeads
  exact ⟨F,E,J,by simpa only [hTEleven] using hTWord,
    by simpa only [hAFour,hCWord,hCFive] using hAWord,
    by simpa only [hDNine] using hDWord,
    hFState,hFMapFive,hFExactFive,hEState,hEMap,hEExact,hJReverse,hFHeads⟩

theorem phase6_terminal_nine_target_eleven_ten_fifteen_cut
    (Y F : List Nat)
    (hYState : Terminal16State (Y++[10,13]) 9)
    (hYMap : AlignedPaddedState Y (11::F) 1 1 0 2 2 1)
    (hYExact : paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=11::F)
    (hFHeads : F.headD 0=10 ∨ F.headD 0=15) :
    ∃ Z, Y=18::Z ∧ Terminal16State (Z++[10,13]) 9 ∧
      AlignedPaddedState Z F 1 1 0 9 2 1 ∧
      paddedScan (aligned Z 1 1) 1 0
        (8+exitCarry (aligned Z 1 1).reverse 0) 2=F := by
  have hFNe : F≠[] := by
    intro hn
    have hh : F.headD 0=0 := by rw [hn]; rfl
    omega
  obtain ⟨x,Z,s,g,u,i,hYWord,hx,hs,hg,hu,hi,hZ,hZReverse,hSource,hGDef,
      hZImage,hZImageReverse,hBoundary,hCut⟩ :=
    aligned_padded_nine_step Y F 1 1 0 2 2 1 hYMap hFNe
  have hYForm : aligned Y 1 1=g::aligned Z ((x+1)/10) 1 := by
    rw [hYWord,aligned_cons,hZReverse,←hGDef]
  have hCases : (x=14 ∧ s=0 ∧ g=9 ∧ u=0) ∨
      (x=18 ∧ s=1 ∧ g=18) := by
    rcases hBoundary with ⟨hNine,_,hUZero⟩ | hEighteen
    · exact Or.inl ⟨by omega,by omega,hNine,hUZero⟩
    · exact Or.inr ⟨by omega,by omega,hEighteen⟩
  rcases hCases with ⟨hX,hS,hG,hU⟩ | ⟨hX,hS,hG⟩
  · have hZState : Terminal16State (Z++[10,13]) 5 :=
      terminal16_normal_step (Z++[10,13]) 9 14
        (by simpa only [hYWord,hX,List.cons_append] using hYState)
        (by decide) (by decide)
    have hZSourceZero : exitCarry Z.reverse 1=0 := hZReverse.trans hS
    have hZImageOne : bounded (aligned Z 1 1) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hZImage
    have hZImageZero : exitCarry (aligned Z 1 1).reverse 0=0 := by
      simpa only [hX,hU,Nat.reduceAdd,Nat.reduceDiv] using hZImageReverse
    have hYFormNine : aligned Y 1 1=9::aligned Z 1 1 := by
      simpa only [hX,hG,Nat.reduceAdd,Nat.reduceDiv] using hYForm
    have hZExact : paddedScan (aligned Z 1 1) 0 0 9 2=F := by
      have hh := congrArg List.tail hYExact
      simpa only [hYFormNine,padded_scan_cons,List.tail_cons,hZImageZero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    have hZNe : Z≠[] := by
      intro hn
      have hh := hZSourceZero
      simp only [hn,List.reverse_nil,exitCarry] at hh
      omega
    obtain ⟨z,V,hZWord⟩ : ∃ z V, Z=z::V := by
      cases Z with
      | nil => exact False.elim (hZNe rfl)
      | cons z V => exact ⟨z,V,rfl⟩
    have hzLower : 5≤z+1 := by
      have hh := (terminal16_head_bounds (Z++[10,13]) 5 hZState).1
      simpa only [hZWord,List.cons_append,List.headD_cons] using hh
    have hV : bounded V := fun a ha => hZ a
      (by rw [hZWord]; exact List.mem_cons_of_mem z ha)
    let r := exitCarry V.reverse 1
    have hr : r≤1 := exit_bound V.reverse 1 (by decide)
      (fun a ha => hV a (List.mem_reverse.mp ha))
    have hZSourceCell : (z+r)/10=0 := by
      simpa only [hZWord,List.reverse_cons,exit_append,exitCarry,r] using hZSourceZero
    let q := (z+1)%10+(z+r)%10
    let J := aligned V ((z+1)/10) 1
    have hZForm : aligned Z 1 1=q::J := by
      simp only [hZWord,aligned_cons,q,J,r]
    have hJ : bounded J := fun a ha => hZImageOne a
      (by rw [hZForm]; exact List.mem_cons_of_mem q ha)
    let v := exitCarry J.reverse 0
    have hv : v≤1 := exit_bound J.reverse 0 (by decide)
      (fun a ha => hJ a (List.mem_reverse.mp ha))
    have hZImageCell : (q+v)/10=0 := by
      simpa only [hZForm,List.reverse_cons,exit_append,exitCarry,v] using hZImageZero
    have hQDef : q=(z+1)%10+(z+r)%10 := rfl
    have hHead : q%10+9=F.headD 0 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hZExact
      simpa only [hZForm,padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
    omega
  · have hZState : Terminal16State (Z++[10,13]) 9 :=
      terminal16_normal_step (Z++[10,13]) 9 18
        (by simpa only [hYWord,hX,List.cons_append] using hYState)
        (by decide) (by decide)
    have hZSourceOne : exitCarry Z.reverse 1=1 := hZReverse.trans hS
    have hZImageOne : bounded (aligned Z 1 1) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hZImage
    have hZImageU : exitCarry (aligned Z 1 1).reverse 0=u := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hZImageReverse
    have hYFormEighteen : aligned Y 1 1=18::aligned Z 1 1 := by
      simpa only [hX,hG,Nat.reduceAdd,Nat.reduceDiv] using hYForm
    have hPad : (18+exitCarry (aligned Z 1 1).reverse 0)%10=
        8+exitCarry (aligned Z 1 1).reverse 0 := by
      rw [hZImageU]
      omega
    have hZExact : paddedScan (aligned Z 1 1) 1 0
        (8+exitCarry (aligned Z 1 1).reverse 0) 2=F := by
      have hh := congrArg List.tail hYExact
      simpa only [hYFormEighteen,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    have hZMap : AlignedPaddedState Z F 1 1 0 9 2 1 :=
      { source_bounded := hZ
        image_bounded := hZImageOne
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hZSourceOne
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned Z 1 1).reverse 0,
          by decide,by omega,hZExact⟩ }
    exact ⟨Z,by simpa only [hX] using hYWord,hZState,hZMap,hZExact⟩

#print axioms phase8_phase10_zero_nine_complete_cut
#print axioms phase6_terminal_nine_target_eleven_ten_fifteen_cut
end B581Row107ZeroNineCut
end UniformCapLeftTailDynamics
