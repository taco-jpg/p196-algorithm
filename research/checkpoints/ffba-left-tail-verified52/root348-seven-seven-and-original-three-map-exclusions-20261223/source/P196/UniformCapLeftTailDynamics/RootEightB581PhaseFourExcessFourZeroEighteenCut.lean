import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! The remaining phase4 excess14 branch retains its literal marker
until source0 is consumed. Complete target10,10,18 leaves two exact
later states and original scans. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
open TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourExcessFourZeroEighteenCut

theorem phase4_state_three_positive_zero_image_eighteen_cut
    (C R : List Nat)
    (hState : Terminal16State C 3)
    (hMap : AlignedPaddedState C (18::(R++[10])) 0 1 1 9 4 1)
    (hImageZero : exitCarry (aligned C 0 1).reverse 1=0)
    (hExact : paddedScan (aligned C 0 1) 0 1 9 4=18::(R++[10])) :
    ∃ D, C=9::D ∧ Terminal16State D 6 ∧
      AlignedPaddedState D (R++[10]) 0 1 1 9 4 1 ∧
      exitCarry (aligned D 0 1).reverse 1=0 ∧
      paddedScan (aligned D 0 1) 0 1 9 4=R++[10] := by
  obtain ⟨c,D,s,g,u,i,hWord,hc,hs,hg,hu,hi,hD,hReverse,hSource,hGDef,
      hImage,hImageReverse,hCases,hCut⟩ :=
    aligned_padded_nine_step C (R++[10]) 0 1 1 9 4 1 hMap (by simp)
  have hUpper : c≤13 := by
    have hh := (terminal16_head_bounds C 3 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hForm : aligned C 0 1=g::aligned D ((c+0)/10) 1 := by
    rw [hWord,aligned_cons,hReverse,←hGDef]
  have hImageCell : (g+u)/10=0 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,hImageReverse] using hImageZero
  have hValues : c=9 ∧ s=1 ∧ g=9 ∧ u=0 := by
    rcases hCases with ⟨hNine,_,hUZero⟩ | hEighteen <;> omega
  obtain ⟨hC,hS,hG,hU⟩ := hValues
  have hDSource : exitCarry D.reverse 1=1 := hReverse.trans hS
  have hDImage : bounded (aligned D 0 1) := by
    simpa only [hC,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hDImageZero : exitCarry (aligned D 0 1).reverse 1=0 := by
    simpa only [hC,hU,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hFormNine : aligned C 0 1=9::aligned D 0 1 := by
    simpa only [hC,hG,Nat.reduceAdd,Nat.reduceDiv] using hForm
  have hDExact : paddedScan (aligned D 0 1) 0 1 9 4=R++[10] := by
    have hh := congrArg List.tail hExact
    simpa only [hFormNine,padded_scan_cons,List.tail_cons,hDImageZero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hDState : Terminal16State D 6 :=
    terminal16_normal_step D 3 9
      (by simpa only [hWord,hC] using hState) (by decide) (by decide)
  have hDMap : AlignedPaddedState D (R++[10]) 0 1 1 9 4 1 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDSource
      source_reverse_bit := by decide
      scan := ⟨0,9,by decide,by simp only [hDImageZero,Nat.add_zero],hDExact⟩ }
  exact ⟨D,by simpa only [hC] using hWord,hDState,hDMap,hDImageZero,hDExact⟩

theorem phase4_state_eight_zero_source_eighteen_cut
    (C R : List Nat)
    (hState : Terminal16State C 8)
    (hMap : AlignedPaddedState C (18::(R++[10])) 0 1 1 9 4 0)
    (hExact : paddedScan (aligned C 0 1) 1 1
      (8+exitCarry (aligned C 0 1).reverse 1) 4=18::(R++[10])) :
    ∃ D, C=9::D ∧ Terminal16State D 1 ∧
      AlignedPaddedState D (R++[10]) 0 1 1 9 4 0 ∧
      paddedScan (aligned D 0 1) 1 1
        (8+exitCarry (aligned D 0 1).reverse 1) 4=R++[10] := by
  obtain ⟨c,D,s,g,u,i,hWord,hc,hs,hg,hu,hi,hD,hReverse,hSource,hGDef,
      hImage,hImageReverse,hCases,hCut⟩ :=
    aligned_padded_nine_step C (R++[10]) 0 1 1 9 4 0 hMap (by simp)
  have hForm : aligned C 0 1=g::aligned D ((c+0)/10) 1 := by
    rw [hWord,aligned_cons,hReverse,←hGDef]
  have hWholeImage : exitCarry (aligned C 0 1).reverse 1=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,hImageReverse]
  have hHead : (g+1)%10+(8+(g+u)/10)=18 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hExact
    simpa only [hForm,hWholeImage,padded_scan_cons,List.headD_cons] using hh
  have hValues : c=9 ∧ s=0 ∧ g=18 := by omega
  obtain ⟨hC,hS,hG⟩ := hValues
  have hDSource : exitCarry D.reverse 1=0 := hReverse.trans hS
  have hDImage : bounded (aligned D 0 1) := by
    simpa only [hC,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hDImageU : exitCarry (aligned D 0 1).reverse 1=u := by
    simpa only [hC,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hFormEighteen : aligned C 0 1=18::aligned D 0 1 := by
    simpa only [hC,hG,Nat.reduceAdd,Nat.reduceDiv] using hForm
  have hPad : (18+exitCarry (aligned D 0 1).reverse 1)%10=
      8+exitCarry (aligned D 0 1).reverse 1 := by
    rw [hDImageU]
    omega
  have hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=R++[10] := by
    have hh := congrArg List.tail hExact
    simpa only [hFormEighteen,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
  have hDState : Terminal16State D 1 :=
    terminal16_normal_step D 8 9
      (by simpa only [hWord,hC] using hState) (by decide) (by decide)
  have hDMap : AlignedPaddedState D (R++[10]) 0 1 1 9 4 0 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDSource
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry (aligned D 0 1).reverse 1,
        by decide,by omega,hDExact⟩ }
  exact ⟨D,by simpa only [hC] using hWord,hDState,hDMap,hDExact⟩

theorem phase4_excess_four_zero_ten_eighteen_complete_cut
    (A R : List Nat)
    (hState : Terminal16State (14::A) 4)
    (hMap : AlignedPaddedState A (10::10::18::(R++[10])) 1 1 1 9 4 0)
    (hImageZero : exitCarry (aligned A 1 1).reverse 1=0)
    (hExact : paddedScan (aligned A 1 1) 0 1 9 4=10::10::18::(R++[10])) :
    (∃ D, A=0::4::9::D ∧ Terminal16State D 6 ∧
      AlignedPaddedState D (R++[10]) 0 1 1 9 4 1 ∧
      exitCarry (aligned D 0 1).reverse 1=0 ∧
      paddedScan (aligned D 0 1) 0 1 9 4=R++[10]) ∨
    (∃ D, A=0::9::9::D ∧ Terminal16State D 1 ∧
      AlignedPaddedState D (R++[10]) 0 1 1 9 4 0 ∧
      paddedScan (aligned D 0 1) 1 1
        (8+exitCarry (aligned D 0 1).reverse 1) 4=R++[10]) := by
  obtain ⟨a,B,s,k,hWord,ha,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step A (10::18::(R++[10])) 1 1 1 9 4 0 1
      hMap (by simp) (by decide) (by decide)
  have hValues : a=0 ∧ s=0 ∧ k=0 := by
    have hCases : (a=0 ∧ s=0 ∧ k=0) ∨ (a=4 ∧ s=1 ∧ k=1) := by omega
    rcases hCases with hZero | ⟨hFour,hS,hK⟩
    · exact hZero
    · have hForm : aligned A 1 1=10::aligned B 0 1 := by
        simp only [hWord,aligned_cons,hNext.source_reverse,hFour,hS,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hh : (10+exitCarry (aligned B 0 1).reverse 1)/10=0 := by
        simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hImageZero
      omega
  obtain ⟨hA,hS,hK⟩ := hValues
  have hBMap : AlignedPaddedState B (10::18::(R++[10])) 0 1 1 1 4 0 := by
    simpa only [hS] using hNext
  have hBState : Terminal16State B 1 :=
    terminal16_excess_low_including_zero_step B 4 0 (by decide)
      (by simpa only [hWord,hA] using hState)
  have hBImageBit : exitCarry (aligned B 0 1).reverse 1≤1 :=
    exit_bound (aligned B 0 1).reverse 1 (by decide)
      (fun x hx => hBMap.image_bounded x (List.mem_reverse.mp hx))
  have hForm : aligned A 1 1=1::aligned B 0 1 := by
    simp only [hWord,aligned_cons,hBMap.source_reverse,hA,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hBPad : (1+exitCarry (aligned B 0 1).reverse 1)%10=
      1+exitCarry (aligned B 0 1).reverse 1 := by omega
  have hBExact : paddedScan (aligned B 0 1) 0 1
      (1+exitCarry (aligned B 0 1).reverse 1) 4=10::18::(R++[10]) := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hBPad] using hh
  obtain ⟨b,C,r,g,u,i,hBWord,hb,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
      hCImage,hCImageReverse,hBoundary,hCut⟩ :=
    aligned_padded_nine_step B (18::(R++[10])) 0 1 1 1 4 0 hBMap (by simp)
  have hBCases : (b=4 ∧ r=1 ∧ g=9 ∧ u=0) ∨ (b=9 ∧ r=0 ∧ g=18) := by
    rcases hBoundary with ⟨hNine,hI,hU⟩ | hEighteen <;> omega
  have hBForm : aligned B 0 1=g::aligned C ((b+0)/10) 1 := by
    rw [hBWord,aligned_cons,hCReverse,←hGDef]
  rcases hBCases with ⟨hBVal,hR,hG,hU⟩ | ⟨hBVal,hR,hG⟩
  · have hCSource : exitCarry C.reverse 1=1 := hCReverse.trans hR
    have hCImageBound : bounded (aligned C 0 1) := by
      simpa only [hBVal,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageZero : exitCarry (aligned C 0 1).reverse 1=0 := by
      simpa only [hBVal,hU,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hFormNine : aligned B 0 1=9::aligned C 0 1 := by
      simpa only [hBVal,hG,Nat.reduceAdd,Nat.reduceDiv] using hBForm
    have hCExact : paddedScan (aligned C 0 1) 0 1 9 4=18::(R++[10]) := by
      have hh := congrArg List.tail hBExact
      simpa only [hFormNine,padded_scan_cons,List.tail_cons,hCImageZero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    have hCState : Terminal16State C 3 :=
      terminal16_normal_step C 1 4
        (by simpa only [hBWord,hBVal] using hBState) (by decide) (by decide)
    have hCMap : AlignedPaddedState C (18::(R++[10])) 0 1 1 9 4 1 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by simp only [hCImageZero,Nat.add_zero],hCExact⟩ }
    obtain ⟨D,hCWord,hDState,hDMap,hDImageZero,hDExact⟩ :=
      phase4_state_three_positive_zero_image_eighteen_cut C R
        hCState hCMap hCImageZero hCExact
    exact Or.inl ⟨D,by rw [hWord,hA,hBWord,hBVal,hCWord],
      hDState,hDMap,hDImageZero,hDExact⟩
  · have hCSource : exitCarry C.reverse 1=0 := hCReverse.trans hR
    have hCImageBound : bounded (aligned C 0 1) := by
      simpa only [hBVal,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageU : exitCarry (aligned C 0 1).reverse 1=u := by
      simpa only [hBVal,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hFormEighteen : aligned B 0 1=18::aligned C 0 1 := by
      simpa only [hBVal,hG,Nat.reduceAdd,Nat.reduceDiv] using hBForm
    have hCPad : (18+exitCarry (aligned C 0 1).reverse 1)%10=
        8+exitCarry (aligned C 0 1).reverse 1 := by
      rw [hCImageU]
      omega
    have hCExact : paddedScan (aligned C 0 1) 1 1
        (8+exitCarry (aligned C 0 1).reverse 1) 4=18::(R++[10]) := by
      have hh := congrArg List.tail hBExact
      simpa only [hFormEighteen,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hCPad] using hh
    have hCState : Terminal16State C 8 :=
      terminal16_normal_step C 1 9
        (by simpa only [hBWord,hBVal] using hBState) (by decide) (by decide)
    have hCMap : AlignedPaddedState C (18::(R++[10])) 0 1 1 9 4 0 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned C 0 1).reverse 1,
          by decide,by omega,hCExact⟩ }
    obtain ⟨D,hCWord,hDState,hDMap,hDExact⟩ :=
      phase4_state_eight_zero_source_eighteen_cut C R hCState hCMap hCExact
    exact Or.inr ⟨D,by rw [hWord,hA,hBWord,hBVal,hCWord],
      hDState,hDMap,hDExact⟩

#print axioms phase4_state_three_positive_zero_image_eighteen_cut
#print axioms phase4_state_eight_zero_source_eighteen_cut
#print axioms phase4_excess_four_zero_ten_eighteen_complete_cut
end B581PhaseFourExcessFourZeroEighteenCut
end UniformCapLeftTailDynamics
