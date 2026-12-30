import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTargetThreeCut
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! Exact phase4 ten-stem residuals. Source terminal states have no
appended suffix, while the complete target suffix [10] remains literal.
The v15 deficit is retained as Terminal16State (2::V) 3; no terminal
state on V is inferred from that deficit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFourTargetThreeCut AlignedPaddedNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourTenStem

theorem phase4_state_four_target_ten_cut
    (H Z : List Nat) (hZNonempty : Z≠[])
    (hState : Terminal16State H 4)
    (hData : AlignedPaddedState H (10::Z) 0 1 1 10 4 1)
    (hImageZero : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 1 1 9 4=10::Z) :
    ∃ K, H=10::K ∧ Terminal16State K 6 ∧
      AlignedPaddedState K Z 1 1 1 0 4 0 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 1
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1) 4=Z := by
  have hHNonempty : H≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_cons] at hLength
    have hZLength : Z.length=0 := by omega
    exact hZNonempty (List.length_eq_zero.mp hZLength)
  obtain ⟨x,K,a,M,s,hWord,hx,hK,hsDef,hs,haDef,hForm,ha,hM,hMForm⟩ :=
    aligned_first_cell H
      (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 0
      hData.source_bounded hData.image_bounded rfl hHNonempty
  let u := exitCarry M.reverse 1
  have huDef : u=exitCarry M.reverse 1 := rfl
  have hu : u≤1 := exit_bound M.reverse 1 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,←hsDef]
      using hData.source_reverse
  have hImage : (a+u)/10=0 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hImageZero
  have hHead : (a+1)%10+9=10 := by
    have h := congrArg (fun W : List Nat => W.headD 0) hMap
    simpa only [hForm,padded_scan_cons,List.headD_cons] using h
  have hValues : x=10 ∧ s=0 ∧ a=0 := by omega
  obtain ⟨hX,hS,hA⟩ := hValues
  have hReverseK : exitCarry K.reverse 1=0 := hsDef.symm.trans hS
  have hMShape : M=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hMForm
  have hImageK : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) := by
    simpa only [hMShape] using hM
  have hMod : u%10=u := by omega
  have hTailM : paddedScan M 0 1 u 4=Z := by
    have h := congrArg List.tail hMap
    simpa only [hForm,padded_scan_cons,List.tail_cons,←huDef,hA,
      Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,hMod] using h
  have hTailMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1) 4=Z := by
    simpa only [huDef,hMShape] using hTailM
  have hStateK : Terminal16State K 6 :=
    terminal16_normal_step K 4 10
      (by simpa only [hWord,hX] using hState) (by decide) (by decide)
  have hNext : AlignedPaddedState K Z 1 1 1 0 4 0 :=
    { source_bounded := hK
      image_bounded := hImageK
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverseK
      source_reverse_bit := by decide
      scan := ⟨0,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1,
        by decide,by omega,hTailMap⟩ }
  exact ⟨K,by simpa only [hX] using hWord,hStateK,hNext,hTailMap⟩

private theorem phase4_state_six_target_nine_cut
    (K Z : List Nat) (hZNonempty : Z≠[])
    (hState : Terminal16State K 6)
    (hData : AlignedPaddedState K (9::Z) 1 1 1 0 4 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1) 4=
      9::Z) :
    (∃ L, K=8::L ∧ Terminal16State L 2 ∧
      AlignedPaddedState L Z 0 1 1 9 4 1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 1
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 1) 4=Z) ∨
    (∃ L, K=9::L ∧ Terminal16State L 3 ∧
      AlignedPaddedState L Z 1 1 1 9 4 0 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).reverse 1=0 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) 0 1 9 4=Z) := by
  obtain ⟨x,L,s,g,u,i,hWord,hx,hs,hg,hu,hi,hL,hReverseL0,hSource,hGDef,
    hLImage,hImagePort,hBoundary,hExistentialTail⟩ :=
    aligned_padded_nine_step K Z 1 1 1 0 4 0 hData hZNonempty
  have hBound := (terminal16_head_bounds K 6 hState).1
  have hxLower : 6≤x+1 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hBound
  have hCases : (x=8 ∧ s=1 ∧ g=18) ∨ (x=9 ∧ s=0 ∧ g=9 ∧ u=0) := by omega
  rcases hCases with ⟨hX,hS,hG⟩ | ⟨hX,hS,hG,hU⟩
  · have hReverseL : exitCarry L.reverse 1=1 := hReverseL0.trans hS
    have hImageL : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hLImage
    have hStateL : Terminal16State L 2 :=
      terminal16_normal_step L 6 8
        (by simpa only [hWord,hX] using hState) (by decide) (by decide)
    let M := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
    have hMBit : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
      (fun a ha => hImageL a (List.mem_reverse.mp ha))
    have hImageK :
        N152CarrySeparation.NeutralRunInverse.aligned K 1 1=18::M := by
      simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hReverseL,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    have hPad : (18+exitCarry M.reverse 1)%10=8+exitCarry M.reverse 1 := by omega
    have hMapL : paddedScan M 1 1 (8+exitCarry M.reverse 1) 4=Z := by
      have h := congrArg List.tail hMap
      simpa only [hImageK,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hNext : AlignedPaddedState L Z 0 1 1 9 4 1 :=
      { source_bounded := hL
        image_bounded := hImageL
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverseL
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry M.reverse 1,by decide,by omega,hMapL⟩ }
    exact Or.inl ⟨L,by simpa only [hX] using hWord,hStateL,hNext,hMapL⟩
  · have hReverseL : exitCarry L.reverse 1=0 := hReverseL0.trans hS
    have hImageL : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hLImage
    have hImageZero : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).reverse 1=0 := by
      simpa only [hX,hU,Nat.reduceAdd,Nat.reduceDiv] using hImagePort
    have hStateL : Terminal16State L 3 :=
      terminal16_normal_step L 6 9
        (by simpa only [hWord,hX] using hState) (by decide) (by decide)
    have hImageK :
        N152CarrySeparation.NeutralRunInverse.aligned K 1 1=
        9::N152CarrySeparation.NeutralRunInverse.aligned L 1 1 := by
      simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hReverseL,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hMapL : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) 0 1 9 4=Z := by
      have h := congrArg List.tail hMap
      simpa only [hImageK,padded_scan_cons,List.tail_cons,hImageZero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hNext : AlignedPaddedState L Z 1 1 1 9 4 0 :=
      { source_bounded := hL
        image_bounded := hImageL
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hReverseL
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by omega,hMapL⟩ }
    exact Or.inr ⟨L,by simpa only [hX] using hWord,hStateL,hNext,hImageZero,hMapL⟩

def PhaseFourTenStemMap
    (V R : List Nat) (l p : Nat) : Prop :=
  AlignedPaddedState V (R++[10]) l 1 1 p 4 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V l 1) 0 1
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V l 1).reverse 1) 4=R++[10]

def PhaseFourTenStemResidual (D R : List Nat) (v : Nat) : Prop :=
  (v=10 ∧ ∃ V, D=[4,10,8,10]++V ∧
    Terminal16State V 8 ∧ PhaseFourTenStemMap V R 1 1) ∨
  (v=15 ∧ ∃ V, D=[4,10,9,2]++V ∧
    Terminal16State (2::V) 3 ∧ PhaseFourTenStemMap V R 0 6) ∨
  (v=12 ∧ ∃ V, D=[4,10,8,11]++V ∧
    Terminal16State V 9 ∧ PhaseFourTenStemMap V R 1 3) ∨
  (v=17 ∧ ∃ V, D=[4,10,9,3]++V ∧
    Terminal16State V 0 ∧ PhaseFourTenStemMap V R 0 8)

private theorem phase4_state_two_following_cut
    (L R : List Nat) (v : Nat)
    (hv : v=10 ∨ v=15 ∨ v=12 ∨ v=17)
    (hState : Terminal16State L 2)
    (hData : AlignedPaddedState L (v::(R++[10])) 0 1 1 9 4 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 1
      (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 1) 4=
      v::(R++[10])) :
    (v=10 ∧ ∃ V, L=10::V ∧
      Terminal16State V 8 ∧ PhaseFourTenStemMap V R 1 1) ∨
    (v=12 ∧ ∃ V, L=11::V ∧
      Terminal16State V 9 ∧ PhaseFourTenStemMap V R 1 3) := by
  have hRNonempty : R++[10]≠[] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hDiffLower : 1≤v-9 := by omega
  have hDiffUpper : v-9≤8 := by omega
  have hTarget : 9+(v-9)=v := by omega
  have hNormal : AlignedPaddedState L ((9+(v-9))::(R++[10])) 0 1 1 9 4 1 := by
    simpa only [hTarget] using hData
  obtain ⟨x,V,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step L (R++[10]) 0 1 1 9 4 1 (v-9)
      hNormal hRNonempty hDiffLower hDiffUpper
  have hBound := (terminal16_head_bounds L 2 hState).2
  have hxUpper : x≤12 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hBound
  have hValues : (v=10 ∧ x=10 ∧ s=1) ∨ (v=12 ∧ x=11 ∧ s=1) := by omega
  rcases hValues with ⟨hV,hX,hS⟩ | ⟨hV,hX,hS⟩
  · have hDataV : AlignedPaddedState V (R++[10]) 1 1 1 1 4 1 := by
      simpa only [hV,hS,Nat.reduceSub] using hNext
    have hReverseV : exitCarry V.reverse 1=1 := hDataV.source_reverse
    let M := N152CarrySeparation.NeutralRunInverse.aligned V 1 1
    have hMBit : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
      (fun a ha => hDataV.image_bounded a (List.mem_reverse.mp ha))
    have hImageL :
        N152CarrySeparation.NeutralRunInverse.aligned L 0 1=1::M := by
      simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hReverseV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    have hPad : (1+exitCarry M.reverse 1)%10=1+exitCarry M.reverse 1 := by omega
    have hMapV : paddedScan M 0 1 (1+exitCarry M.reverse 1) 4=R++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageL,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hStateV : Terminal16State V 8 :=
      terminal16_normal_step V 2 10
        (by simpa only [hWord,hX] using hState) (by decide) (by decide)
    exact Or.inl ⟨hV,V,by simpa only [hX] using hWord,
      hStateV,hDataV,hMapV⟩
  · have hDataV : AlignedPaddedState V (R++[10]) 1 1 1 3 4 1 := by
      simpa only [hV,hS,Nat.reduceSub] using hNext
    have hReverseV : exitCarry V.reverse 1=1 := hDataV.source_reverse
    let M := N152CarrySeparation.NeutralRunInverse.aligned V 1 1
    have hMBit : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
      (fun a ha => hDataV.image_bounded a (List.mem_reverse.mp ha))
    have hImageL :
        N152CarrySeparation.NeutralRunInverse.aligned L 0 1=3::M := by
      simp only [hWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hReverseV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    have hPad : (3+exitCarry M.reverse 1)%10=3+exitCarry M.reverse 1 := by omega
    have hMapV : paddedScan M 0 1 (3+exitCarry M.reverse 1) 4=R++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageL,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hStateV : Terminal16State V 9 :=
      terminal16_normal_step V 2 11
        (by simpa only [hWord,hX] using hState) (by decide) (by decide)
    exact Or.inr ⟨hV,V,by simpa only [hX] using hWord,
      hStateV,hDataV,hMapV⟩

private theorem phase4_state_three_following_cut
    (L R : List Nat) (v : Nat)
    (hv : v=10 ∨ v=15 ∨ v=12 ∨ v=17)
    (hState : Terminal16State L 3)
    (hData : AlignedPaddedState L (v::(R++[10])) 1 1 1 9 4 0)
    (hImageZero : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1).reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 1) 0 1 9 4=
      v::(R++[10])) :
    (v=15 ∧ ∃ V, L=2::V ∧
      Terminal16State (2::V) 3 ∧ PhaseFourTenStemMap V R 0 6) ∨
    (v=17 ∧ ∃ V, L=3::V ∧
      Terminal16State V 0 ∧ PhaseFourTenStemMap V R 0 8) := by
  have hRNonempty : R++[10]≠[] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hDiffLower : 1≤v-9 := by omega
  have hDiffUpper : v-9≤8 := by omega
  have hTarget : 9+(v-9)=v := by omega
  have hNormal : AlignedPaddedState L ((9+(v-9))::(R++[10])) 1 1 1 9 4 0 := by
    simpa only [hTarget] using hData
  obtain ⟨x,V,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step L (R++[10]) 1 1 1 9 4 0 (v-9)
      hNormal hRNonempty hDiffLower hDiffUpper
  have hBound := (terminal16_head_bounds L 3 hState).1
  have hxLower : 3≤x+1 := by
    simpa only [hWord,List.cons_append,List.headD_cons] using hBound
  have hLow : (x+1)/10=0 := by omega
  have hReverseV0 : exitCarry V.reverse 1=s := hNext.source_reverse
  let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
  let g := (x+1)%10+(x+s)%10
  have hM : bounded M := hNext.image_bounded
  have hMBit : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun a ha => hM a (List.mem_reverse.mp ha))
  have hImageL :
      N152CarrySeparation.NeutralRunInverse.aligned L 1 1=g::M := by
    simp only [hWord,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hReverseV0,hLow,g,M]
  have hImageCell : (g+exitCarry M.reverse 1)/10=0 := by
    simpa only [hImageL,List.reverse_cons,exit_append,exitCarry] using hImageZero
  have hValues : (v=15 ∧ x=2 ∧ s=1) ∨ (v=17 ∧ x=3 ∧ s=1) := by
    dsimp only [g] at hImageCell
    omega
  rcases hValues with ⟨hV,hX,hS⟩ | ⟨hV,hX,hS⟩
  · have hDataV : AlignedPaddedState V (R++[10]) 0 1 1 6 4 1 := by
      simpa only [hV,hS,Nat.reduceSub] using hNext
    have hG : g=6 := by
      simp only [g,hX,hS,Nat.reduceAdd,Nat.reduceMod]
    have hPad : (6+exitCarry M.reverse 1)%10=6+exitCarry M.reverse 1 := by omega
    have hMapV : paddedScan M 0 1 (6+exitCarry M.reverse 1) 4=R++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageL,padded_scan_cons,List.tail_cons,hG,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hDeficitState : Terminal16State (2::V) 3 := by
      simpa only [hWord,hX] using hState
    exact Or.inl ⟨hV,V,by simpa only [hX] using hWord,
      hDeficitState,hDataV,hMapV⟩
  · have hDataV : AlignedPaddedState V (R++[10]) 0 1 1 8 4 1 := by
      simpa only [hV,hS,Nat.reduceSub] using hNext
    have hG : g=8 := by
      simp only [g,hX,hS,Nat.reduceAdd,Nat.reduceMod]
    have hPad : (8+exitCarry M.reverse 1)%10=8+exitCarry M.reverse 1 := by omega
    have hMapV : paddedScan M 0 1 (8+exitCarry M.reverse 1) 4=R++[10] := by
      have h := congrArg List.tail hMap
      simpa only [hImageL,padded_scan_cons,List.tail_cons,hG,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hStateV : Terminal16State V 0 :=
      terminal16_normal_step V 3 3
        (by simpa only [hWord,hX] using hState) (by decide) (by decide)
    exact Or.inr ⟨hV,V,by simpa only [hX] using hWord,
      hStateV,hDataV,hMapV⟩

theorem phase4_ten_stem_complete_cut
    (D R : List Nat) (v : Nat)
    (hv : v=10 ∨ v=15 ∨ v=12 ∨ v=17)
    (hState : Terminal16State D 0)
    (hData : AlignedPaddedState D (3::10::9::v::(R++[10])) 0 1 1 4 4 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1) 4=
      3::10::9::v::(R++[10])) :
    PhaseFourTenStemResidual D R v := by
  obtain ⟨H,hDWord,hStateH,hDataH,hImageHReverse,hMapH⟩ :=
    phase4_terminal_zero_target_three_cut D (10::9::v::(R++[10]))
      (by intro h; cases h) hState hData hMap
  obtain ⟨K,hHWord,hStateK,hDataK,hMapK⟩ :=
    phase4_state_four_target_ten_cut H (9::v::(R++[10]))
      (by intro h; cases h) hStateH hDataH hImageHReverse hMapH
  have hCases := phase4_state_six_target_nine_cut K (v::(R++[10]))
    (by intro h; cases h) hStateK hDataK hMapK
  rcases hCases with ⟨L,hKWord,hStateL,hDataL,hMapL⟩ |
    ⟨L,hKWord,hStateL,hDataL,hImageLZero,hMapL⟩
  · have hFinal := phase4_state_two_following_cut L R v hv hStateL hDataL hMapL
    rcases hFinal with ⟨hV,V,hLWord,hStateV,hFinalMap⟩ |
      ⟨hV,V,hLWord,hStateV,hFinalMap⟩
    · have hDShape : D=[4,10,8,10]++V := by
        simp only [hDWord,hHWord,hKWord,hLWord,List.cons_append,List.nil_append]
      exact Or.inl ⟨hV,V,hDShape,hStateV,hFinalMap⟩
    · have hDShape : D=[4,10,8,11]++V := by
        simp only [hDWord,hHWord,hKWord,hLWord,List.cons_append,List.nil_append]
      exact Or.inr (Or.inr (Or.inl ⟨hV,V,hDShape,hStateV,hFinalMap⟩))
  · have hFinal := phase4_state_three_following_cut L R v hv hStateL hDataL
      hImageLZero hMapL
    rcases hFinal with ⟨hV,V,hLWord,hStateV,hFinalMap⟩ |
      ⟨hV,V,hLWord,hStateV,hFinalMap⟩
    · have hDShape : D=[4,10,9,2]++V := by
        simp only [hDWord,hHWord,hKWord,hLWord,List.cons_append,List.nil_append]
      exact Or.inr (Or.inl ⟨hV,V,hDShape,hStateV,hFinalMap⟩)
    · have hDShape : D=[4,10,9,3]++V := by
        simp only [hDWord,hHWord,hKWord,hLWord,List.cons_append,List.nil_append]
      exact Or.inr (Or.inr (Or.inr ⟨hV,V,hDShape,hStateV,hFinalMap⟩))

#print axioms phase4_state_four_target_ten_cut
#print axioms phase4_state_six_target_nine_cut
#print axioms phase4_state_two_following_cut
#print axioms phase4_state_three_following_cut
#print axioms phase4_ten_stem_complete_cut
end B581PhaseFourTenStem
end UniformCapLeftTailDynamics
