import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The c2 fifteen-w5 branch at the original target 5,5,d.
Both complete maps retain their own image reverse carry and literal
terminal suffix. The conclusion keeps Terminal16State (6::W) 7.
No terminal state on W is inferred from that deficit, and no use of
the pending deficit-step supplier occurs. The first-two-cell result
holds for arbitrary d, so it also covers the original d=2 or d=6.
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
namespace B581PhaseFourSixC2FifteenFiveCut

theorem phase4_phase6_c2_fifteen_first_six
    (V K R : List Nat) (d : Nat)
    (hVState : Terminal16State V 7)
    (hVData : AlignedPaddedState V (K++[10]) 1 1 1 1 4 0)
    (hVMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
      K++[10])
    (hKState : Terminal16State (K++[10,13]) 1)
    (hKData : AlignedPaddedState K (5::5::d::(R++[4])) 0 1 0 2 2 0)
    (hKMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=
      5::5::d::(R++[4])) :
    ∃ W P, V=6::W ∧ K=6::P ∧
      Terminal16State (6::W) 7 ∧
      AlignedPaddedState W (P++[10]) 0 1 1 5 4 1 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
        P++[10] ∧
      Terminal16State (P++[10,13]) 5 ∧
      AlignedPaddedState P (5::d::(R++[4])) 0 1 0 3 2 0 ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned P 0 1).reverse 0) 2=
        5::d::(R++[4]) := by
  obtain ⟨x,P,s,k,hKWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step K (5::d::(R++[4])) 0 1 0 2 2 0 3
      (by simpa only [Nat.reduceAdd] using hKData)
      (by intro h; cases h) (by decide) (by decide)
  have hKCases : (x=1 ∧ s=1) ∨ (x=6 ∧ s=0) := by omega
  have hVNonempty : V≠[] := by
    intro hEmpty
    have hOneZero : (1 : Nat)=0 := by
      simpa only [hEmpty,List.reverse_nil,exitCarry] using hVData.source_reverse
    omega
  obtain ⟨v,W,g,G,t,hVWord,hv,hW,htDef,ht,hgDef,hImageV,hg,hG,hGForm⟩ :=
    aligned_first_cell V
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 1
      hVData.source_bounded hVData.image_bounded rfl hVNonempty
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hVSource : (v+t)/10=0 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,←htDef]
      using hVData.source_reverse
  have hVLower := (terminal16_head_bounds V 7 hVState).1
  have hvLower : 7≤v+1 := by
    simpa only [hVWord,List.cons_append,List.headD_cons] using hVLower
  have hVImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1=
      (g+u)/10 := by
    simp only [hImageV,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : g%10+(1+(g+u)/10)=x := by
    have h := congrArg (fun L : List Nat => L.headD 0) hVMap
    rw [hVImageReverse,hImageV] at h
    simpa only [padded_scan_cons,Nat.add_zero,
      hKWord,List.cons_append,List.headD_cons] using h
  have hValues : x=6 ∧ s=0 ∧ v=6 ∧ t=1 ∧ g=14 := by omega
  obtain ⟨hX,hS,hV,hT,hGHead⟩ := hValues
  have hKHead : K=6::P := by simpa only [hX] using hKWord
  have hVHead : V=6::W := by simpa only [hV] using hVWord
  have hWReverse : exitCarry W.reverse 1=1 := htDef.symm.trans hT
  have hGShape : G=N152CarrySeparation.NeutralRunInverse.aligned W 0 1 := by
    simpa only [hV,Nat.reduceAdd,Nat.reduceDiv] using hGForm
  have hWImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) := by
    simpa only [hGShape] using hG
  have hVPad : (14+exitCarry G.reverse 1)%10=4+exitCarry G.reverse 1 := by
    change (14+u)%10=4+u
    omega
  have hWMapG : paddedScan G 1 1 (4+exitCarry G.reverse 1) 4=P++[10] := by
    have h := congrArg List.tail hVMap
    simpa only [hImageV,padded_scan_cons,hGHead,hKHead,List.cons_append,
      List.tail_cons,Nat.reduceAdd,Nat.reduceDiv,hVPad] using h
  have hWMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      P++[10] := by
    simpa only [hGShape] using hWMapG
  have hWData : AlignedPaddedState W (P++[10]) 0 1 1 5 4 1 :=
    { source_bounded := hW
      image_bounded := hWImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hWReverse
      source_reverse_bit := by decide
      scan := ⟨1,4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1,
        by decide,by omega,hWMap⟩ }
  have hLiteralV : Terminal16State (6::W) 7 := by
    simpa only [hVHead] using hVState
  have hPData : AlignedPaddedState P (5::d::(R++[4])) 0 1 0 3 2 0 := by
    simpa only [hS] using hNext
  have hPState : Terminal16State (P++[10,13]) 5 :=
    terminal16_normal_step (P++[10,13]) 1 6
      (by simpa only [hKHead,List.cons_append] using hKState)
      (by decide) (by decide)
  let M := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hMBit : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun a ha => hPData.image_bounded a (List.mem_reverse.mp ha))
  have hKImage :
      N152CarrySeparation.NeutralRunInverse.aligned K 0 1=12::M := by
    simp only [hKHead,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hPData.source_reverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
  have hKPad : (12+exitCarry M.reverse 0)%10=2+exitCarry M.reverse 0 := by omega
  have hPMap : paddedScan M 1 0 (2+exitCarry M.reverse 0) 2=
      5::d::(R++[4]) := by
    have h := congrArg List.tail hKMap
    simpa only [hKImage,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hKPad] using h
  exact ⟨W,P,hVHead,hKHead,hLiteralV,hWData,hWMap,hPState,hPData,hPMap⟩

def C2FifteenFivePrefixData (V K R : List Nat) (d : Nat) : Prop :=
  ∃ W T, V=6::W ∧ K=6::5::T ∧
    Terminal16State (6::W) 7 ∧
    AlignedPaddedState W ((5::T)++[10]) 0 1 1 5 4 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      (5::T)++[10] ∧
    Terminal16State ((5::T)++[10,13]) 5 ∧
    Terminal16State (T++[10,13]) 0 ∧
    AlignedPaddedState T (d::(R++[4])) 0 1 0 2 2 1 ∧
    paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
      d::(R++[4])

theorem phase4_phase6_c2_fifteen_five_complete_cut
    (V K R : List Nat) (d : Nat)
    (hVState : Terminal16State V 7)
    (hVData : AlignedPaddedState V (K++[10]) 1 1 1 1 4 0)
    (hVMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 1) 4=
      K++[10])
    (hKState : Terminal16State (K++[10,13]) 1)
    (hKData : AlignedPaddedState K (5::5::d::(R++[4])) 0 1 0 2 2 0)
    (hKMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned K 0 1) 1 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 0 1).reverse 0) 2=
      5::5::d::(R++[4])) :
    C2FifteenFivePrefixData V K R d := by
  obtain ⟨W,P,hVWord,hKWord,hLiteralV,hWData,hWMap,hPState,hPData,hPMap⟩ :=
    phase4_phase6_c2_fifteen_first_six V K R d
      hVState hVData hVMap hKState hKData hKMap
  obtain ⟨y,T,s,k,hPWord,hy,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step P (d::(R++[4])) 0 1 0 3 2 0 2
      (by simpa only [Nat.reduceAdd] using hPData)
      (by intro h; cases h) (by decide) (by decide)
  have hPLower := (terminal16_head_bounds (P++[10,13]) 5 hPState).1
  have hyLower : 5≤y+1 := by
    simpa only [hPWord,List.cons_append,List.headD_cons] using hPLower
  have hValues : y=5 ∧ s=1 := by omega
  obtain ⟨hY,hS⟩ := hValues
  have hPHead : P=5::T := by simpa only [hY] using hPWord
  have hTData : AlignedPaddedState T (d::(R++[4])) 0 1 0 2 2 1 := by
    simpa only [hS] using hNext
  have hTState : Terminal16State (T++[10,13]) 0 :=
    terminal16_normal_step (T++[10,13]) 5 5
      (by simpa only [hPHead,List.cons_append] using hPState)
      (by decide) (by decide)
  let M := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  have hMBit : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun a ha => hTData.image_bounded a (List.mem_reverse.mp ha))
  have hPImage :
      N152CarrySeparation.NeutralRunInverse.aligned P 0 1=11::M := by
    simp only [hPHead,N152CarrySeparation.NeutralRunInverse.aligned_cons,
      hTData.source_reverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
  have hPPad : (11+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by omega
  have hTMap : paddedScan M 1 0 (1+exitCarry M.reverse 0) 2=d::(R++[4]) := by
    have h := congrArg List.tail hPMap
    simpa only [hPImage,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPPad] using h
  have hKShape : K=6::5::T :=
    hKWord.trans (congrArg (fun L : List Nat => 6::L) hPHead)
  have hWDataT : AlignedPaddedState W ((5::T)++[10]) 0 1 1 5 4 1 := by
    simpa only [hPHead] using hWData
  have hWMapT : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned W 0 1) 1 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 0 1).reverse 1) 4=
      (5::T)++[10] := by
    simpa only [hPHead] using hWMap
  have hFiveState : Terminal16State ((5::T)++[10,13]) 5 := by
    simpa only [hPHead] using hPState
  exact ⟨W,T,hVWord,hKShape,hLiteralV,hWDataT,hWMapT,hFiveState,hTState,hTData,hTMap⟩

#print axioms phase4_phase6_c2_fifteen_first_six
#print axioms phase4_phase6_c2_fifteen_five_complete_cut
end B581PhaseFourSixC2FifteenFiveCut
end UniformCapLeftTailDynamics
