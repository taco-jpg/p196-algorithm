import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourTargetThreeCut

/-! The phase4 continuation of the phase6 fifteen stem.
The terminal states are on the actual complete Q3 residuals, without
an appended source suffix. The target suffix [10] remains literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581PhaseFourTargetThreeCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourFifteenStem

def PhaseFourFifteenStemCase
    (D R prefix : List Nat) (b p : Nat) : Prop :=
  ∃ V, D=prefix++V ∧ Terminal16State V b ∧
    AlignedPaddedState V (R++[10]) 1 1 1 p 4 0 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=R++[10]

def PhaseFourFifteenStemResidual (D R : List Nat) (w : Nat) : Prop :=
  (w=5 ∧ PhaseFourFifteenStemCase D R [4,12,11,10] 7 1) ∨
  (w=7 ∧ PhaseFourFifteenStemCase D R [4,12,11,11] 8 3)

theorem phase4_fifteen_stem_complete_cut
    (D R : List Nat) (w : Nat) (hw : w=5 ∨ w=7)
    (hState : Terminal16State D 0)
    (hData : AlignedPaddedState D (3::15::9::w::(R++[10])) 0 1 1 4 4 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 1
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1) 4=
      3::15::9::w::(R++[10])) :
    PhaseFourFifteenStemResidual D R w := by
  obtain ⟨H,hDWord,hStateH,hDataH,hImageHReverse,hMapH⟩ :=
    phase4_terminal_zero_target_three_cut D (15::9::w::(R++[10]))
      (by intro h; cases h) hState hData hMap
  obtain ⟨x,F,s,k,hHWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step H (9::w::(R++[10])) 0 1 1 10 4 1 5
      hDataH (by intro h; cases h) (by decide) (by decide)
  have hBoundH := (terminal16_head_bounds H 4 hStateH).2
  have hxUpper : x≤14 := by
    simpa only [hHWord,List.cons_append,List.headD_cons] using hBoundH
  have hValues : x=12 ∧ s=1 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hDataF : AlignedPaddedState F (9::w::(R++[10])) 1 1 1 5 4 1 := by
    simpa only [hS] using hNext
  have hReverseF : exitCarry F.reverse 1=1 := hDataF.source_reverse
  have hStateF : Terminal16State F 8 :=
    terminal16_normal_step F 4 12
      (by simpa only [hHWord,hX] using hStateH) (by decide) (by decide)
  let M := N152CarrySeparation.NeutralRunInverse.aligned F 1 1
  have hM : bounded M := hDataF.image_bounded
  have hMBit : exitCarry M.reverse 1≤1 := exit_bound M.reverse 1 (by decide)
    (fun a ha => hM a (List.mem_reverse.mp ha))
  have hImageH :
      N152CarrySeparation.NeutralRunInverse.aligned H 0 1=5::M := by
    simp only [hHWord,hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hReverseF,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
  have hPadH : (5+exitCarry M.reverse 1)%10=5+exitCarry M.reverse 1 := by omega
  have hMapF : paddedScan M 0 1 (5+exitCarry M.reverse 1) 4=
      9::w::(R++[10]) := by
    have h := congrArg List.tail hMapH
    simpa only [hImageH,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPadH] using h
  obtain ⟨y,T,t,k2,hFWord,hy,ht,hk2,hCell2,hNext2⟩ :=
    aligned_padded_normal_step F (w::(R++[10])) 1 1 1 5 4 1 4
      hDataF (by intro h; cases h) (by decide) (by decide)
  have hCases : (y=11 ∧ t=1) ∨ (y=16 ∧ t=0) := by omega
  have hRNonempty : R++[10]≠[] := by
    intro h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hDiffLower : 1≤w-4 := by omega
  have hDiffUpper : w-4≤8 := by omega
  have hTarget : 4+(w-4)=w := by omega
  rcases hCases with ⟨hY,hT⟩ | ⟨hY,hT⟩
  · have hDataT : AlignedPaddedState T (w::(R++[10])) 1 1 1 4 4 1 := by
      simpa only [hT] using hNext2
    have hReverseT : exitCarry T.reverse 1=1 := hDataT.source_reverse
    have hStateT : Terminal16State T 3 :=
      terminal16_normal_step T 8 11
        (by simpa only [hFWord,hY] using hStateF) (by decide) (by decide)
    let N := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
    have hN : bounded N := hDataT.image_bounded
    have hNBit : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun a ha => hN a (List.mem_reverse.mp ha))
    have hImageF : M=4::N := by
      dsimp only [M,N]
      simp only [hFWord,hY,N152CarrySeparation.NeutralRunInverse.aligned_cons,
        hReverseT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hPadF : (4+exitCarry N.reverse 1)%10=4+exitCarry N.reverse 1 := by omega
    have hMapT : paddedScan N 0 1 (4+exitCarry N.reverse 1) 4=
        w::(R++[10]) := by
      have h := congrArg List.tail hMapF
      simpa only [hImageF,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPadF] using h
    have hNormalT : AlignedPaddedState T ((4+(w-4))::(R++[10])) 1 1 1 4 4 1 := by
      simpa only [hTarget] using hDataT
    obtain ⟨z,V,u,k3,hTWord,hz,hu,hk3,hCell3,hNext3⟩ :=
      aligned_padded_normal_step T (R++[10]) 1 1 1 4 4 1 (w-4)
        hNormalT hRNonempty hDiffLower hDiffUpper
    have hBoundT := (terminal16_head_bounds T 3 hStateT).2
    have hzUpper : z≤13 := by
      simpa only [hTWord,List.cons_append,List.headD_cons] using hBoundT
    have hFinalCases : (w=5 ∧ z=10 ∧ u=0) ∨ (w=7 ∧ z=11 ∧ u=0) := by omega
    rcases hFinalCases with ⟨hW,hZ,hU⟩ | ⟨hW,hZ,hU⟩
    · have hReverseV : exitCarry V.reverse 1=0 := by
        simpa only [hU] using hNext3.source_reverse
      have hDataV : AlignedPaddedState V (R++[10]) 1 1 1 1 4 0 := by
        simpa only [hW,hU,Nat.reduceSub] using hNext3
      let P := N152CarrySeparation.NeutralRunInverse.aligned V 1 1
      have hP : bounded P := hDataV.image_bounded
      have hPBit : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
        (fun a ha => hP a (List.mem_reverse.mp ha))
      have hImageT : N=1::P := by
        dsimp only [N,P]
        simp only [hTWord,hZ,N152CarrySeparation.NeutralRunInverse.aligned_cons,
          hReverseV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hPadT : (1+exitCarry P.reverse 1)%10=1+exitCarry P.reverse 1 := by omega
      have hMapV : paddedScan P 0 1 (1+exitCarry P.reverse 1) 4=R++[10] := by
        have h := congrArg List.tail hMapT
        simpa only [hImageT,padded_scan_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv,hPadT] using h
      have hStateV : Terminal16State V 7 :=
        terminal16_normal_step V 3 10
          (by simpa only [hTWord,hZ] using hStateT) (by decide) (by decide)
      have hDShape : D=[4,12,11,10]++V := by
        simp only [hDWord,hHWord,hX,hFWord,hY,hTWord,hZ,
          List.cons_append,List.nil_append]
      exact Or.inl ⟨hW,⟨V,hDShape,hStateV,hDataV,hMapV⟩⟩
    · have hReverseV : exitCarry V.reverse 1=0 := by
        simpa only [hU] using hNext3.source_reverse
      have hDataV : AlignedPaddedState V (R++[10]) 1 1 1 3 4 0 := by
        simpa only [hW,hU,Nat.reduceSub] using hNext3
      let P := N152CarrySeparation.NeutralRunInverse.aligned V 1 1
      have hP : bounded P := hDataV.image_bounded
      have hPBit : exitCarry P.reverse 1≤1 := exit_bound P.reverse 1 (by decide)
        (fun a ha => hP a (List.mem_reverse.mp ha))
      have hImageT : N=3::P := by
        dsimp only [N,P]
        simp only [hTWord,hZ,N152CarrySeparation.NeutralRunInverse.aligned_cons,
          hReverseV,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hPadT : (3+exitCarry P.reverse 1)%10=3+exitCarry P.reverse 1 := by omega
      have hMapV : paddedScan P 0 1 (3+exitCarry P.reverse 1) 4=R++[10] := by
        have h := congrArg List.tail hMapT
        simpa only [hImageT,padded_scan_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv,hPadT] using h
      have hStateV : Terminal16State V 8 :=
        terminal16_normal_step V 3 11
          (by simpa only [hTWord,hZ] using hStateT) (by decide) (by decide)
      have hDShape : D=[4,12,11,11]++V := by
        simp only [hDWord,hHWord,hX,hFWord,hY,hTWord,hZ,
          List.cons_append,List.nil_append]
      exact Or.inr ⟨hW,⟨V,hDShape,hStateV,hDataV,hMapV⟩⟩
  · have hDataT : AlignedPaddedState T (w::(R++[10])) 1 1 1 4 4 0 := by
      simpa only [hT] using hNext2
    have hStateT : Terminal16State T 8 :=
      terminal16_normal_step T 8 16
        (by simpa only [hFWord,hY] using hStateF) (by decide) (by decide)
    have hNormalT : AlignedPaddedState T ((4+(w-4))::(R++[10])) 1 1 1 4 4 0 := by
      simpa only [hTarget] using hDataT
    obtain ⟨z,V,u,k3,hTWord,hz,hu,hk3,hCell3,hNext3⟩ :=
      aligned_padded_normal_step T (R++[10]) 1 1 1 4 4 0 (w-4)
        hNormalT hRNonempty hDiffLower hDiffUpper
    have hBoundT := (terminal16_head_bounds T 8 hStateT).1
    have hzLower : 8≤z+1 := by
      simpa only [hTWord,List.cons_append,List.headD_cons] using hBoundT
    omega

#print axioms phase4_fifteen_stem_complete_cut
end B581PhaseFourFifteenStem
end UniformCapLeftTailDynamics
