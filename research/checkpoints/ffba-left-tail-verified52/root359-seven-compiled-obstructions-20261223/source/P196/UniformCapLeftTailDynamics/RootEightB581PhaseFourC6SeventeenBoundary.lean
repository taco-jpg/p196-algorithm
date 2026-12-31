import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep

/-! The phase4 target17 boundary retains the two different source markers.
The state4 branch keeps its literal excess14; the state9 branch keeps
its literal deficit8 and uses the existing pending deficit transport.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open AlignedPaddedNineBoundary TerminalSixteenDeficitStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourC6SeventeenBoundary

theorem phase4_terminal_four_seventeen_boundary
    (W L : List Nat)
    (hState : Terminal16State W 4)
    (hMap : AlignedPaddedState W (17::(L++[10])) 1 1 1 8 4 1) :
    ∃ A, W=14::A ∧ Terminal16State (14::A) 4 ∧
      AlignedPaddedState A (L++[10]) 1 1 1 9 4 0 ∧
      exitCarry (aligned A 1 1).reverse 1=0 ∧
      paddedScan (aligned A 1 1) 0 1 9 4=L++[10] := by
  obtain ⟨x,A,s,g,u,i,hWord,hx,hs,hg,hu,hi,hA,hReverse,hSource,hGDef,
      hImage,hImageReverse,hCases,hCut⟩ :=
    aligned_padded_nine_step W (L++[10]) 1 1 1 8 4 1 hMap (by simp)
  have hUpper : x≤14 := by
    have hh := (terminal16_head_bounds W 4 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=14 ∧ s=0 ∧ g=9 ∧ i=0 ∧ u=0 := by omega
  obtain ⟨hX,hS,hG,hI,hU⟩ := hValues
  have hASource : exitCarry A.reverse 1=0 := hReverse.trans hS
  have hAImage : bounded (aligned A 1 1) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hAImageReverse : exitCarry (aligned A 1 1).reverse 1=0 := by
    simpa only [hX,hU,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hAExact : paddedScan (aligned A 1 1) 0 1 9 4=L++[10] := by
    simpa only [hX,hG,hI,hU,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
  have hAMap : AlignedPaddedState A (L++[10]) 1 1 1 9 4 0 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hASource
      source_reverse_bit := by decide
      scan := ⟨0,9,by decide,by omega,hAExact⟩ }
  have hLiteral : Terminal16State (14::A) 4 := by
    simpa only [hWord,hX] using hState
  exact ⟨A,by simpa only [hX] using hWord,hLiteral,hAMap,
    hAImageReverse,hAExact⟩

theorem phase4_terminal_nine_seventeen_boundary
    (W L : List Nat)
    (hState : Terminal16State W 9)
    (hMap : AlignedPaddedState W (17::(L++[10])) 1 1 1 8 4 0)
    (hExact : paddedScan (aligned W 1 1) 1 1
      (7+exitCarry (aligned W 1 1).reverse 1) 4=17::(L++[10])) :
    ∃ A, W=8::A ∧ Terminal16State (8::A) 9 ∧
      Terminal16State A 10 ∧
      AlignedPaddedState A (L++[10]) 0 1 1 9 4 1 ∧
      paddedScan (aligned A 0 1) 1 1
        (8+exitCarry (aligned A 0 1).reverse 1) 4=L++[10] := by
  obtain ⟨x,A,s,g,u,i,hWord,hx,hs,hg,hu,hi,hA,hReverse,hSource,hGDef,
      hImage,hImageReverse,hCases,hCut⟩ :=
    aligned_padded_nine_step W (L++[10]) 1 1 1 8 4 0 hMap (by simp)
  have hForm : aligned W 1 1=g::aligned A ((x+1)/10) 1 := by
    rw [hWord,aligned_cons,hReverse,←hGDef]
  have hImageWhole : exitCarry (aligned W 1 1).reverse 1=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,hImageReverse]
  have hHead : (g+1)%10+(7+(g+u)/10)=17 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hExact
    simpa only [hImageWhole,hForm,padded_scan_cons,List.headD_cons] using hh
  have hValues : x=8 ∧ s=1 ∧ g=18 := by omega
  obtain ⟨hX,hS,hG⟩ := hValues
  have hASource : exitCarry A.reverse 1=1 := hReverse.trans hS
  have hAImage : bounded (aligned A 0 1) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hAImageReverse : exitCarry (aligned A 0 1).reverse 1=u := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hGForward : (g+i)/10=1 := by omega
  have hPad : (g+u)%10=8+u := by omega
  have hNormalized : paddedScan (aligned A 0 1) 1 1 (8+u) 4=L++[10] := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv,hGForward,hPad] using hCut
  have hAExact : paddedScan (aligned A 0 1) 1 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=L++[10] := by
    simpa only [←hAImageReverse] using hNormalized
  have hLiteral : Terminal16State (8::A) 9 := by
    simpa only [hWord,hX] using hState
  have hAState : Terminal16State A 10 :=
    terminal16_deficit_step A 9 (by decide)
      (by simpa only [Nat.reduceSub] using hLiteral)
  have hAMap : AlignedPaddedState A (L++[10]) 0 1 1 9 4 1 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hASource
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry (aligned A 0 1).reverse 1,
        by decide,by omega,hAExact⟩ }
  exact ⟨A,by simpa only [hX] using hWord,hLiteral,hAState,hAMap,hAExact⟩

#print axioms phase4_terminal_four_seventeen_boundary
#print axioms phase4_terminal_nine_seventeen_boundary
end B581PhaseFourC6SeventeenBoundary
end UniformCapLeftTailDynamics
