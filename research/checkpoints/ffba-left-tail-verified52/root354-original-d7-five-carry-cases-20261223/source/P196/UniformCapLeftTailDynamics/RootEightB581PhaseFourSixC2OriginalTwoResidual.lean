import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSixC2FifteenFiveCut
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! Exact original c2/d2 residual, joining the same W and T.
The exceptional target-2 cell is split before its original scan is tailed.
The second map rejects W's head 9 and refines its head 14 to 14,18.
Every source and image reverse carry, reflected inlet, and appended suffix
is retained. The literal Terminal16State (6::W) 7 remains literal;
no deficit-step theorem or terminal state on W is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFourSixC2FifteenFiveCut AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSixC2OriginalTwoResidual

def PhaseSixOriginalTwoTailData (T R : List Nat) : Prop :=
  (∃ G, T=9::G ∧ Terminal16State (G++[10,13]) 9 ∧
    AlignedPaddedState G (R++[4]) 0 1 0 0 2 1 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1).reverse 0=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1) 1 0 0 2=R++[4]) ∨
  (∃ G, T=10::G ∧ Terminal16State ((10::G)++[10,13]) 0 ∧
    AlignedPaddedState G (R++[4]) 1 1 0 0 2 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0) 2=R++[4])

theorem phase6_terminal_zero_original_two_cut
    (T R : List Nat)
    (hState : Terminal16State (T++[10,13]) 0)
    (hData : AlignedPaddedState T (2::(R++[4])) 0 1 0 2 2 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
      2::(R++[4])) :
    PhaseSixOriginalTwoTailData T R := by
  have hTNonempty : T≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_cons,List.length_append] at hLength
    omega
  obtain ⟨x,G,g,A,s,hTWord,hx,hG,hsDef,hs,hgDef,hImageT,hg,hA,hAForm⟩ :=
    aligned_first_cell T
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0
      hData.source_bounded hData.image_bounded rfl hTNonempty
  let u := exitCarry A.reverse 0
  have hu : u≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
      using hData.source_reverse
  have hBound := (terminal16_head_bounds (T++[10,13]) 0 hState).2
  have hxTen : x≤10 := by
    simpa only [hTWord,List.cons_append,List.headD_cons,Nat.zero_add] using hBound
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=
      (g+u)/10 := by
    simp only [hImageT,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(1+(g+u)/10)=2 := by
    have h := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImageReverse,hImageT] at h
    simpa only [padded_scan_cons,List.headD_cons] using h
  have hCases : (x=9 ∧ s=1 ∧ g=9 ∧ u=1) ∨ (x=10 ∧ s=0 ∧ g=0) := by
    omega
  rcases hCases with ⟨hX,hS,hGHead,hU⟩|⟨hX,hS,hGHead⟩
  · have hWord : T=9::G := by simpa only [hX] using hTWord
    have hReverse : exitCarry G.reverse 1=1 := hsDef.symm.trans hS
    have hShape : A=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hAForm
    have hAReverse : exitCarry A.reverse 0=1 := hU
    have hGImageReverse :
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned G 0 1).reverse 0=1 := by
      simpa only [hShape] using hAReverse
    have hTailMapA : paddedScan A 1 0 0 2=R++[4] := by
      have h := congrArg List.tail hMap
      simpa only [hImageT,padded_scan_cons,hGHead,hAReverse,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned G 0 1) 1 0 0 2=R++[4] := by
      simpa only [hShape] using hTailMapA
    have hTailData : AlignedPaddedState G (R++[4]) 0 1 0 0 2 1 :=
      { source_bounded := hG
        image_bounded := by simpa only [hShape] using hA
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTailMap⟩ }
    have hTailState : Terminal16State (G++[10,13]) 9 :=
      terminal16_normal_step (G++[10,13]) 0 9
        (by simpa only [hWord,List.cons_append] using hState)
        (by decide) (by decide)
    exact Or.inl ⟨G,hWord,hTailState,hTailData,hGImageReverse,hTailMap⟩
  · have hWord : T=10::G := by simpa only [hX] using hTWord
    have hReverse : exitCarry G.reverse 1=0 := hsDef.symm.trans hS
    have hShape : A=N152CarrySeparation.NeutralRunInverse.aligned G 1 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hAForm
    have hPad : (0+exitCarry A.reverse 0)%10=exitCarry A.reverse 0 := by
      change (0+u)%10=u
      omega
    have hTailMapA : paddedScan A 0 0 (exitCarry A.reverse 0) 2=R++[4] := by
      have h := congrArg List.tail hMap
      simpa only [hImageT,padded_scan_cons,hGHead,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0) 2=
        R++[4] := by
      simpa only [hShape] using hTailMapA
    have hTailData : AlignedPaddedState G (R++[4]) 1 1 0 0 2 0 :=
      { source_bounded := hG
        image_bounded := by simpa only [hShape] using hA
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0,
          by decide,by omega,hTailMap⟩ }
    have hLiteral : Terminal16State ((10::G)++[10,13]) 0 := by
      simpa only [hWord] using hState
    exact Or.inr ⟨G,hWord,hLiteral,hTailData,hTailMap⟩

def PhaseFourOriginalFiveTailData (W T : List Nat) : Prop :=
  (∃ A, W=9::A ∧
    AlignedPaddedState A (T++[10]) 0 1 1 0 4 1 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1 0 4=T++[10]) ∨
  (∃ A, W=10::A ∧
    AlignedPaddedState A (T++[10]) 1 1 1 0 4 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=T++[10]) ∨
  (∃ A, W=14::A ∧
    AlignedPaddedState A (T++[10]) 1 1 1 0 4 1 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1 0 4=T++[10])

theorem phase4_original_five_first_cut
    (W T : List Nat)
    (hData : AlignedPaddedState W ((5::T)++[10]) 0 1 1 5 4 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      (5::T)++[10]) :
    PhaseFourOriginalFiveTailData W T := by
  have hWNonempty : W≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_cons,List.length_append] at hLength
    omega
  obtain ⟨x,A,g,M,s,hWWord,hx,hA,hsDef,hs,hgDef,hImageW,hg,hM,hMForm⟩ :=
    aligned_first_cell W
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 0
      hData.source_bounded hData.image_bounded rfl hWNonempty
  let u := exitCarry M.reverse 1
  have hu : u≤1 := exit_bound M.reverse 1 (by decide)
    (fun a ha => hM a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
      using hData.source_reverse
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1=
      (g+u)/10 := by
    simp only [hImageW,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(4+(g+u)/10)=5 := by
    have h := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImageReverse,hImageW] at h
    simpa only [padded_scan_cons,List.cons_append,List.headD_cons] using h
  have hCases :
      (x=9 ∧ s=1 ∧ g=9 ∧ u=1) ∨
      (x=10 ∧ s=0 ∧ g=0) ∨
      (x=14 ∧ s=1 ∧ g=9 ∧ u=1) := by omega
  rcases hCases with ⟨hX,hS,hGHead,hU⟩|⟨hX,hS,hGHead⟩|⟨hX,hS,hGHead,hU⟩
  · have hWord : W=9::A := by simpa only [hX] using hWWord
    have hReverse : exitCarry A.reverse 1=1 := hsDef.symm.trans hS
    have hShape : M=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hMReverse : exitCarry M.reverse 1=1 := hU
    have hAImageReverse :
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=1 := by
      simpa only [hShape] using hMReverse
    have hTailMapM : paddedScan M 1 1 0 4=T++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageW,padded_scan_cons,hGHead,hMReverse,List.cons_append,
        List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1 0 4=T++[10] := by
      simpa only [hShape] using hTailMapM
    have hTailData : AlignedPaddedState A (T++[10]) 0 1 1 0 4 1 :=
      { source_bounded := hA
        image_bounded := by simpa only [hShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTailMap⟩ }
    exact Or.inl ⟨A,hWord,hTailData,hAImageReverse,hTailMap⟩
  · have hWord : W=10::A := by simpa only [hX] using hWWord
    have hReverse : exitCarry A.reverse 1=0 := hsDef.symm.trans hS
    have hShape : M=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hPad : (0+exitCarry M.reverse 1)%10=exitCarry M.reverse 1 := by
      change (0+u)%10=u
      omega
    have hTailMapM : paddedScan M 0 1 (exitCarry M.reverse 1) 4=T++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageW,padded_scan_cons,hGHead,List.cons_append,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=T++[10] := by
      simpa only [hShape] using hTailMapM
    have hTailData : AlignedPaddedState A (T++[10]) 1 1 1 0 4 0 :=
      { source_bounded := hA
        image_bounded := by simpa only [hShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1,
          by decide,by omega,hTailMap⟩ }
    exact Or.inr (Or.inl ⟨A,hWord,hTailData,hTailMap⟩)
  · have hWord : W=14::A := by simpa only [hX] using hWWord
    have hReverse : exitCarry A.reverse 1=1 := hsDef.symm.trans hS
    have hShape : M=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hMReverse : exitCarry M.reverse 1=1 := hU
    have hAImageReverse :
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1=1 := by
      simpa only [hShape] using hMReverse
    have hTailMapM : paddedScan M 1 1 0 4=T++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageW,padded_scan_cons,hGHead,hMReverse,List.cons_append,
        List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hTailMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1 0 4=T++[10] := by
      simpa only [hShape] using hTailMapM
    have hTailData : AlignedPaddedState A (T++[10]) 1 1 1 0 4 1 :=
      { source_bounded := hA
        image_bounded := by simpa only [hShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverse
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTailMap⟩ }
    exact Or.inr (Or.inr ⟨A,hWord,hTailData,hAImageReverse,hTailMap⟩)

private theorem phase4_zero_pad_nine_low_zero_impossible
    (A G : List Nat)
    (hData : AlignedPaddedState A ((9::G)++[10]) 0 1 1 0 4 1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=1) :
    False := by
  have hTailNonempty : G++[10]≠[] := by
    intro h
    have hLength := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨x,B,s,g,u,i,hWord,hx,hs,hg,hu,hi,hB,hBReverse,hSource,hGDef,
      hImageB,hImageBReverse,hCases,hTailMap⟩ :=
    aligned_padded_nine_step A (G++[10]) 0 1 1 0 4 1
      (by simpa only [Nat.reduceAdd,List.cons_append] using hData) hTailNonempty
  have hForm :
      N152CarrySeparation.NeutralRunInverse.aligned A 0 1=
      g::N152CarrySeparation.NeutralRunInverse.aligned B ((x+0)/10) 1 := by
    simp only [hWord,aligned_cons,hBReverse,←hGDef]
  have hHeadReverse : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,hImageBReverse]
      using hImageReverse
  rcases hCases with ⟨hNine,hI,hU⟩|hEighteen <;> omega

private theorem phase4_zero_pad_nine_low_one_cut
    (A G : List Nat)
    (hData : AlignedPaddedState A ((9::G)++[10]) 1 1 1 0 4 1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1=1) :
    ∃ B, A=18::B ∧
      AlignedPaddedState B (G++[10]) 1 1 1 9 4 1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 1 1
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
        G++[10] := by
  have hTailNonempty : G++[10]≠[] := by
    intro h
    have hLength := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨x,B,s,g,u,i,hWord,hx,hs,hg,hu,hi,hB,hBReverse,hSource,hGDef,
      hImageB,hImageBReverse,hCases,hTailMap⟩ :=
    aligned_padded_nine_step A (G++[10]) 1 1 1 0 4 1
      (by simpa only [Nat.reduceAdd,List.cons_append] using hData) hTailNonempty
  have hForm :
      N152CarrySeparation.NeutralRunInverse.aligned A 1 1=
      g::N152CarrySeparation.NeutralRunInverse.aligned B ((x+1)/10) 1 := by
    simp only [hWord,aligned_cons,hBReverse,←hGDef]
  have hHeadReverse : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,hImageBReverse]
      using hImageReverse
  have hGHead : g=18 := by
    rcases hCases with ⟨hNine,hI,hU⟩|hEighteen
    · omega
    · exact hEighteen
  have hValues : x=18 ∧ s=1 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hBWord : A=18::B := by simpa only [hX] using hWord
  have hBSource : exitCarry B.reverse 1=1 := by
    simpa only [hS] using hBReverse
  have hImageBound : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImageB
  have hUDef : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1=u := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImageBReverse
  have hOuter : (18+i)/10=1 := by omega
  have hPad : (18+u)%10=8+u := by omega
  have hTailRaw : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 1 1 (8+u) 4=
      G++[10] := by
    simpa only [hX,hGHead,Nat.reduceAdd,Nat.reduceDiv,hOuter,hPad] using hTailMap
  have hTail : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 1 1
      (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      G++[10] := by
    simpa only [hUDef] using hTailRaw
  have hTailData : AlignedPaddedState B (G++[10]) 1 1 1 9 4 1 :=
    { source_bounded := hB
      image_bounded := hImageBound
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hBSource
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1,
        by decide,by omega,hTail⟩ }
  exact ⟨B,hBWord,hTailData,hTail⟩

def C2FifteenOriginalTwoCoupledData (W T R : List Nat) : Prop :=
  (∃ A G, W=10::A ∧ T=9::G ∧
    Terminal16State (G++[10,13]) 9 ∧
    AlignedPaddedState A ((9::G)++[10]) 1 1 1 0 4 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      (9::G)++[10] ∧
    AlignedPaddedState G (R++[4]) 0 1 0 0 2 1 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1).reverse 0=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1) 1 0 0 2=R++[4]) ∨
  (∃ A G, W=14::18::A ∧ T=9::G ∧
    Terminal16State (G++[10,13]) 9 ∧
    AlignedPaddedState A (G++[10]) 1 1 1 9 4 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
      (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=G++[10] ∧
    AlignedPaddedState G (R++[4]) 0 1 0 0 2 1 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1).reverse 0=1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned G 0 1) 1 0 0 2=R++[4]) ∨
  (∃ A G, W=10::A ∧ T=10::G ∧
    Terminal16State ((10::G)++[10,13]) 0 ∧
    AlignedPaddedState A ((10::G)++[10]) 1 1 1 0 4 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      (10::G)++[10] ∧
    AlignedPaddedState G (R++[4]) 1 1 0 0 2 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned G 1 1) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned G 1 1).reverse 0) 2=R++[4])

theorem phase4_phase6_original_two_same_tail_cut
    (W T R : List Nat)
    (hWData : AlignedPaddedState W ((5::T)++[10]) 0 1 1 5 4 1)
    (hWMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      (5::T)++[10])
    (hTState : Terminal16State (T++[10,13]) 0)
    (hTData : AlignedPaddedState T (2::(R++[4])) 0 1 0 2 2 1)
    (hTMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
      2::(R++[4])) :
    C2FifteenOriginalTwoCoupledData W T R := by
  have hTCases := phase6_terminal_zero_original_two_cut T R hTState hTData hTMap
  have hWCases := phase4_original_five_first_cut W T hWData hWMap
  rcases hTCases with ⟨G,hTWord,hGState,hGData,hGImage,hGMap⟩|
      ⟨G,hTWord,hGLiteral,hGData,hGMap⟩
  · rcases hWCases with ⟨A,hWWord,hAData,hAImage,hAMap⟩|
        ⟨A,hWWord,hAData,hAMap⟩|⟨A,hWWord,hAData,hAImage,hAMap⟩
    · exact False.elim (phase4_zero_pad_nine_low_zero_impossible A G
        (by simpa only [hTWord] using hAData) hAImage)
    · exact Or.inl ⟨A,G,hWWord,hTWord,hGState,
        by simpa only [hTWord] using hAData,
        by simpa only [hTWord] using hAMap,hGData,hGImage,hGMap⟩
    · obtain ⟨B,hAWord,hBData,hBMap⟩ :=
        phase4_zero_pad_nine_low_one_cut A G
          (by simpa only [hTWord] using hAData) hAImage
      have hWShape : W=14::18::B :=
        hWWord.trans (congrArg (fun L : List Nat => 14::L) hAWord)
      exact Or.inr (Or.inl ⟨B,G,hWShape,hTWord,hGState,
        hBData,hBMap,hGData,hGImage,hGMap⟩)
  · rcases hWCases with ⟨A,hWWord,hAData,hAImage,hAMap⟩|
        ⟨A,hWWord,hAData,hAMap⟩|⟨A,hWWord,hAData,hAImage,hAMap⟩
    · have hBound := (scan4_head_bounds
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1 0
        (by decide)).2
      rw [hAMap] at hBound
      simp only [hTWord,List.cons_append,List.headD_cons,Nat.zero_add] at hBound
      omega
    · exact Or.inr (Or.inr ⟨A,G,hWWord,hTWord,hGLiteral,
        by simpa only [hTWord] using hAData,
        by simpa only [hTWord] using hAMap,hGData,hGMap⟩)
    · have hBound := (scan4_head_bounds
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1 0
        (by decide)).2
      rw [hAMap] at hBound
      simp only [hTWord,List.cons_append,List.headD_cons,Nat.zero_add] at hBound
      omega

theorem phase4_phase6_c2_fifteen_original_two_complete_cut
    (V K R : List Nat)
    (hData : C2FifteenFivePrefixData V K R 2) :
    C2FifteenFivePrefixData V K R 2 ∧
      ∃ W T, V=6::W ∧ K=6::5::T ∧ Terminal16State (6::W) 7 ∧
        C2FifteenOriginalTwoCoupledData W T R := by
  have hOriginal := hData
  obtain ⟨W,T,hVWord,hKWord,hLiteral,hWData,hWMap,hFiveState,
      hTState,hTData,hTMap⟩ := hData
  have hCoupled := phase4_phase6_original_two_same_tail_cut W T R
    hWData hWMap hTState hTData hTMap
  exact ⟨hOriginal,W,T,hVWord,hKWord,hLiteral,hCoupled⟩

#print axioms phase6_terminal_zero_original_two_cut
#print axioms phase4_original_five_first_cut
#print axioms phase4_zero_pad_nine_low_zero_impossible
#print axioms phase4_zero_pad_nine_low_one_cut
#print axioms phase4_phase6_original_two_same_tail_cut
#print axioms phase4_phase6_c2_fifteen_original_two_complete_cut
end B581PhaseFourSixC2OriginalTwoResidual
end UniformCapLeftTailDynamics
