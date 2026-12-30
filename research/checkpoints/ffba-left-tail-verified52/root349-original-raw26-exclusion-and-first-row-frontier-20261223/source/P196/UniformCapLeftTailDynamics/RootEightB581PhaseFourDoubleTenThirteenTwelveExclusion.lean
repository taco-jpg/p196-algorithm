import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Complete leading10,10 transports and the original U6 phase4
target10,10,13,12 exclusions. The literal excess14 marker and all
original source/image ports and final10 borders remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B581PhaseFourDoubleTenThirteenTwelveExclusion


theorem phase4_terminal_nine_target_twelve_impossible
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State X 9)
    (hMap : AlignedPaddedState X (12::Z) 1 1 1 4 4 0) :
    False := by
  obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step X Z 1 1 1 4 4 0 8
      hMap hZ (by decide) (by decide)
  have hLower : 9≤x+1 := by
    have hh := (terminal16_head_bounds X 9 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hValues : x=8 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  exact terminal16_deficit_reverse_zero_impossible T 9 (by decide)
    (by simpa only [hWord,hX,Nat.reduceSub] using hState)
    (hTail.source_reverse.trans hS)

theorem phase4_terminal_three_thirteen_twelve_impossible
    (C Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State C 3)
    (hMap : AlignedPaddedState C (13::12::Z) 0 1 1 9 4 1) :
    False := by
  obtain ⟨c,X,s,k,hWord,hc,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step C (12::Z) 0 1 1 9 4 1 4
      hMap (by simp) (by decide) (by decide)
  have hUpper : c≤13 := by
    have hh := (terminal16_head_bounds C 3 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : c=12 ∧ s=0 := by omega
  obtain ⟨hC,hS⟩ := hValues
  have hXState : Terminal16State X 9 :=
    terminal16_normal_step X 3 12
      (by simpa only [hWord,hC] using hState) (by decide) (by decide)
  exact phase4_terminal_nine_target_twelve_impossible X Z hZ hXState
    (by simpa only [hS] using hTail)


theorem phase4_terminal_ten_double_ten_complete_cut
    (A Z : List Nat) (hZ : Z≠[])
    (hAState : Terminal16State A 10)
    (hAMap : AlignedPaddedState A (10::10::Z) 0 1 1 9 4 1)
    (hAExact : paddedScan (aligned A 0 1) 1 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=10::10::Z) :
    ∃ C, A=15::8::C ∧ Terminal16State C 3 ∧
      AlignedPaddedState C Z 0 1 1 9 4 1 ∧
      paddedScan (aligned C 0 1) 1 1
        (8+exitCarry (aligned C 0 1).reverse 1) 4=Z := by
  obtain ⟨a,B,s,k,hAWord,ha,hs,hk,hACell,hBTail⟩ :=
    aligned_padded_normal_step A (10::Z) 0 1 1 9 4 1 1
      hAMap (by simp) (by decide) (by decide)
  have hCases : (a=10 ∧ s=1) ∨ (a=15 ∧ s=0) := by omega
  rcases hCases with ⟨hA,hS⟩ | ⟨hA,hS⟩
  · have hBState : Terminal16State B 0 :=
      terminal16_normal_step B 10 10
        (by simpa only [hAWord,hA] using hAState)
        (by decide) (by decide)
    have hBMap : AlignedPaddedState B (10::Z) 1 1 1 1 4 1 := by
      simpa only [hS] using hBTail
    obtain ⟨x,C,r,g,u,i,hBWord,hx,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
        hCImage,hCImageReverse,hBoundary,hCut⟩ :=
      aligned_padded_nine_step B Z 1 1 1 1 4 1
        hBMap hZ
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds B 0 hBState).2
      simpa only [hBWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    exact False.elim (by
      rcases hBoundary with ⟨hNine,_,_⟩ | hEighteen <;> omega)
  · have hBMap : AlignedPaddedState B (10::Z) 1 1 1 1 4 0 := by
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
        (exitCarry (aligned B 1 1).reverse 1) 4=10::Z := by
      have hh := congrArg List.tail hAExact
      simpa only [hAForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
        Nat.reduceDiv,hBPad] using hh
    obtain ⟨x,C,r,g,u,i,hBWord,hx,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
        hCImage,hCImageReverse,hBoundary,hCut⟩ :=
      aligned_padded_nine_step B Z 1 1 1 1 4 0
        hBMap hZ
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
        (8+exitCarry (aligned C 0 1).reverse 1) 4=Z := by
      have hh := congrArg List.tail hBExact
      simpa only [hBFormEighteen,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hCPad] using hh
    have hBStateFive : Terminal16State B 5 :=
      terminal16_normal_step B 10 15
        (by simpa only [hAWord,hA] using hAState) (by decide) (by decide)
    have hCStateThree : Terminal16State C 3 :=
      terminal16_normal_step C 5 8
        (by simpa only [hBWord,hX] using hBStateFive) (by decide) (by decide)
    have hCMap : AlignedPaddedState C Z 0 1 1 9 4 1 :=
      { source_bounded := hC
        image_bounded := hCImageZeroLow
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSourceOne
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned C 0 1).reverse 1,
          by decide,by omega,hCExact⟩ }
    exact ⟨C,by rw [hAWord,hA,hBWord,hX],hCStateThree,hCMap,hCExact⟩


theorem phase4_excess_four_double_ten_complete_cut
    (A Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (14::A) 4)
    (hMap : AlignedPaddedState A (10::10::Z) 1 1 1 9 4 0)
    (hImageZero : exitCarry (aligned A 1 1).reverse 1=0)
    (hExact : paddedScan (aligned A 1 1) 0 1 9 4=10::10::Z) :
    (∃ C, A=0::4::C ∧ Terminal16State C 3 ∧
      AlignedPaddedState C Z 0 1 1 9 4 1 ∧
      exitCarry (aligned C 0 1).reverse 1=0 ∧
      paddedScan (aligned C 0 1) 0 1 9 4=Z) ∨
    (∃ C, A=0::9::C ∧ Terminal16State C 8 ∧
      AlignedPaddedState C Z 0 1 1 9 4 0 ∧
      paddedScan (aligned C 0 1) 1 1
        (8+exitCarry (aligned C 0 1).reverse 1) 4=Z) := by
  obtain ⟨a,B,s,k,hWord,ha,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step A (10::Z) 1 1 1 9 4 0 1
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
  have hBMap : AlignedPaddedState B (10::Z) 0 1 1 1 4 0 := by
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
      (1+exitCarry (aligned B 0 1).reverse 1) 4=10::Z := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hBPad] using hh
  obtain ⟨b,C,r,g,u,i,hBWord,hb,hr,hg,hu,hi,hC,hCReverse,hSource,hGDef,
      hCImage,hCImageReverse,hBoundary,hCut⟩ :=
    aligned_padded_nine_step B Z 0 1 1 1 4 0 hBMap hZ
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
    have hCExact : paddedScan (aligned C 0 1) 0 1 9 4=Z := by
      have hh := congrArg List.tail hBExact
      simpa only [hFormNine,padded_scan_cons,List.tail_cons,hCImageZero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    have hCState : Terminal16State C 3 :=
      terminal16_normal_step C 1 4
        (by simpa only [hBWord,hBVal] using hBState) (by decide) (by decide)
    have hCMap : AlignedPaddedState C Z 0 1 1 9 4 1 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by simp only [hCImageZero,Nat.add_zero],hCExact⟩ }
    exact Or.inl ⟨C,by rw [hWord,hA,hBWord,hBVal],
      hCState,hCMap,hCImageZero,hCExact⟩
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
        (8+exitCarry (aligned C 0 1).reverse 1) 4=Z := by
      have hh := congrArg List.tail hBExact
      simpa only [hFormEighteen,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hCPad] using hh
    have hCState : Terminal16State C 8 :=
      terminal16_normal_step C 1 9
        (by simpa only [hBWord,hBVal] using hBState) (by decide) (by decide)
    have hCMap : AlignedPaddedState C Z 0 1 1 9 4 0 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned C 0 1).reverse 1,
          by decide,by omega,hCExact⟩ }
    exact Or.inr ⟨C,by rw [hWord,hA,hBWord,hBVal],
      hCState,hCMap,hCExact⟩


theorem phase4_terminal_ten_ten_thirteen_twelve_impossible
    (A R : List Nat)
    (hState : Terminal16State A 10)
    (hMap : AlignedPaddedState A (10::10::13::12::(R++[10])) 0 1 1 9 4 1)
    (hExact : paddedScan (aligned A 0 1) 1 1
      (8+exitCarry (aligned A 0 1).reverse 1) 4=10::10::13::12::(R++[10])) :
    False := by
  obtain ⟨C,hWord,hCState,hCMap,hCExact⟩ :=
    phase4_terminal_ten_double_ten_complete_cut A (13::12::(R++[10]))
      (by simp) hState hMap hExact
  exact phase4_terminal_three_thirteen_twelve_impossible C (R++[10])
    (by simp) hCState hCMap

theorem phase4_excess_four_ten_ten_thirteen_twelve_impossible
    (A R : List Nat)
    (hState : Terminal16State (14::A) 4)
    (hMap : AlignedPaddedState A (10::10::13::12::(R++[10])) 1 1 1 9 4 0)
    (hImageZero : exitCarry (aligned A 1 1).reverse 1=0)
    (hExact : paddedScan (aligned A 1 1) 0 1 9 4=10::10::13::12::(R++[10])) :
    False := by
  have hCases := phase4_excess_four_double_ten_complete_cut A
    (13::12::(R++[10])) (by simp) hState hMap hImageZero hExact
  rcases hCases with ⟨C,hWord,hCState,hCMap,hCImage,hCExact⟩ |
      ⟨C,hWord,hCState,hCMap,hCExact⟩
  · exact phase4_terminal_three_thirteen_twelve_impossible C (R++[10])
      (by simp) hCState hCMap
  · obtain ⟨c,T,s,k,hCWord,hc,hs,hk,hCell,hTail⟩ :=
      aligned_padded_normal_step C (12::(R++[10])) 0 1 1 9 4 0 4
        hCMap (by simp) (by decide) (by decide)
    have hLower : 8≤c+1 := by
      have hh := (terminal16_head_bounds C 8 hCState).1
      simpa only [hCWord,List.cons_append,List.headD_cons] using hh
    omega


end B581PhaseFourDoubleTenThirteenTwelveExclusion

#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_terminal_nine_target_twelve_impossible
#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_terminal_three_thirteen_twelve_impossible
#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_terminal_ten_double_ten_complete_cut
#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_excess_four_double_ten_complete_cut
#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_terminal_ten_ten_thirteen_twelve_impossible
#print axioms B581PhaseFourDoubleTenThirteenTwelveExclusion.phase4_excess_four_ten_ten_thirteen_twelve_impossible
end UniformCapLeftTailDynamics
