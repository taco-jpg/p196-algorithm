import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoSourceTwoHeadCut
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoU9SourceThreeExclusion
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! The original phase2 source-two map for the V13/U9 target has
the forced source prefix7,11,8,12. The literal excess12 and the
original forward exit and complete remaining map are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedNineBoundary
open B581PhaseTwoSourceTwoHeadCut B581PhaseTwoU9SourceThreeExclusion
open B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9SevenElevenEightTwelveCut

theorem phase2_u9_source_two_seven_eleven_eight_twelve_cut
    (E R : List Nat)
    (hForward : exitCarry E 0=0)
    (hState : Terminal16State (E++[10]) 2)
    (hMap : AlignedPaddedState E
      (10::8::11::13::14::0::9::(R++[16])) 0 0 0 4 8 0)
    (hExact : paddedScan (aligned E 0 0) 0 0
      (4+exitCarry (aligned E 0 0).reverse 0) 8=
      10::8::11::13::14::0::9::(R++[16])) :
    ∃ T, E=7::11::8::12::T ∧ exitCarry T 1=0 ∧
      Terminal16State (12::(T++[10])) 2 ∧
      AlignedPaddedState T (14::0::9::(R++[16])) 1 0 0 4 8 0 ∧
      paddedScan (aligned T 1 0) 0 0
        (4+exitCarry (aligned T 1 0).reverse 0) 8=
        14::0::9::(R++[16]) := by
  obtain ⟨a,F,s,k,hEWord,hECases,hFForward,hFState,hFMap,hFExact⟩ :=
    phase2_source_two_ten_twelve_complete_cut E (8::11::13::14::0::9::R) 10
      (Or.inl rfl) hForward hState hMap hExact
  have hEValues : a=7 ∧ s=1 ∧ k=1 := by
    have hCases : (a=3 ∧ s=0 ∧ k=0) ∨ (a=7 ∧ s=1 ∧ k=1) := by omega
    rcases hCases with ⟨hThree,hS,hK⟩ | hSeven
    · exact False.elim
        (phase2_terminal_one_eight_eleven_thirteen_fourteen_zero_nine_impossible
          F R (by simpa only [hThree,Nat.reduceSub] using hFState)
          (by simpa only [hS,Nat.reduceSub,List.cons_append] using hFMap)
          (by simpa only [hK,Nat.reduceSub,List.cons_append] using hFExact))
    · exact hSeven
  obtain ⟨hEValue,hES,hEK⟩ := hEValues
  have hFStateFive : Terminal16State (F++[10]) 5 := by
    simpa only [hEValue,Nat.reduceSub] using hFState
  have hFMapEight :
      AlignedPaddedState F (8::11::13::14::0::9::(R++[16])) 0 0 0 6 8 1 := by
    simpa only [hES,Nat.reduceSub,List.cons_append] using hFMap
  have hFScan : paddedScan (aligned F 0 0) 1 0
      (5+exitCarry (aligned F 0 0).reverse 0) 8=
      8::11::13::14::0::9::(R++[16]) := by
    simpa only [hEK,Nat.reduceSub,List.cons_append] using hFExact
  obtain ⟨f,G,r,q,hFWord,hf,hr,hq,hFCell,hGMap⟩ :=
    aligned_padded_normal_step F (11::13::14::0::9::(R++[16])) 0 0 0 6 8 1 2
      hFMapEight (by simp) (by decide) (by decide)
  have hFValues : f=11 ∧ r=0 := by
    have hCases : (f=11 ∧ r=0) ∨ (f=15 ∧ r=1) := by omega
    rcases hCases with hEleven | ⟨hFifteen,hR⟩
    · exact hEleven
    · have hGZero : exitCarry G.reverse 0=1 := hGMap.source_reverse.trans hR
      have hMono := phase8_exit_mono G.reverse 0 1 (by decide)
      have hOneBit : exitCarry G.reverse 1≤1 :=
        exit_bound G.reverse 1 (by decide)
          (fun x hx => hGMap.source_bounded x (List.mem_reverse.mp hx))
      have hGOne : exitCarry G.reverse 1=1 := by omega
      have hPadBound : bounded (G++[10]) := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hGMap.source_bounded x hx
        · have hxTen : x=10 := List.mem_singleton.mp hx
          subst x
          decide
      have hPadReverse : exitCarry (G++[10]).reverse 1=1 := by
        rw [List.reverse_append,exit_append]
        change exitCarry G.reverse 1=1
        exact hGOne
      exact False.elim (terminal16_excess_reverse_impossible (G++[10]) 5
        (by simpa only [hFWord,hFifteen,List.cons_append] using hFStateFive)
        hPadBound hPadReverse)
  obtain ⟨hFValue,hFR⟩ := hFValues
  have hGState : Terminal16State (G++[10]) 6 :=
    terminal16_normal_step (G++[10]) 5 11
      (by simpa only [hFWord,hFValue,List.cons_append] using hFStateFive)
      (by decide) (by decide)
  have hGFrame :
      AlignedPaddedState G (11::13::14::0::9::(R++[16])) 1 0 0 2 8 0 := by
    simpa only [hFR] using hGMap
  obtain ⟨x,C,v,g,u,i,hGWord,hx,hv,hg,hu,hi,hC,hCReverse,hSource,hGDef,
      hCImage,hCImageReverse,hBoundary,hCut⟩ :=
    aligned_padded_nine_step G (13::14::0::9::(R++[16])) 1 0 0 2 8 0
      hGFrame (by simp)
  have hLower : 6≤x+1 := by
    have hh := (terminal16_head_bounds (G++[10]) 6 hGState).1
    simpa only [hGWord,List.cons_append,List.headD_cons] using hh
  have hGCases : (x=9 ∧ v=0 ∧ g=9 ∧ u=0 ∧ i=0) ∨
      (x=8 ∧ v=1 ∧ g=18) := by
    rcases hBoundary with ⟨hNine,hI,hU⟩ | hEighteen <;> omega
  rcases hGCases with ⟨hX,hV,hG,hU,hI⟩ | ⟨hX,hV,hG⟩
  · have hCSource : exitCarry C.reverse 0=0 := hCReverse.trans hV
    have hCImageBound : bounded (aligned C 1 0) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageZero : exitCarry (aligned C 1 0).reverse 0=0 := by
      simpa only [hX,hU,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hCExact : paddedScan (aligned C 1 0) 0 0 9 8=
        13::14::0::9::(R++[16]) := by
      simpa only [hX,hG,hU,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using hCut
    have hCState : Terminal16State (C++[10]) 3 :=
      terminal16_normal_step (C++[10]) 6 9
        (by simpa only [hGWord,hX,List.cons_append] using hGState)
        (by decide) (by decide)
    have hCMap : AlignedPaddedState C (13::14::0::9::(R++[16])) 1 0 0 9 8 0 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by simp only [hCImageZero,Nat.add_zero],hCExact⟩ }
    obtain ⟨c,D,w,j,hCWord,hc,hw,hj,hCCell,hDMap⟩ :=
      aligned_padded_normal_step C (14::0::9::(R++[16])) 1 0 0 9 8 0 4
        hCMap (by simp) (by decide) (by decide)
    have hCLower : 3≤c+1 := by
      have hh := (terminal16_head_bounds (C++[10]) 3 hCState).1
      simpa only [hCWord,List.cons_append,List.headD_cons] using hh
    have hCValues : c=6 ∧ w=0 := by omega
    obtain ⟨hCValue,hW⟩ := hCValues
    have hDSource : exitCarry D.reverse 0=0 := hDMap.source_reverse.trans hW
    have hForm : aligned C 1 0=13::aligned D 0 0 := by
      simp only [hCWord,hCValue,aligned_cons,hDSource,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBad : (13+exitCarry (aligned D 0 0).reverse 0)/10=0 := by
      simpa only [hForm,List.reverse_cons,exit_append,exitCarry] using hCImageZero
    omega
  · have hCSource : exitCarry C.reverse 0=1 := hCReverse.trans hV
    have hCImageBound : bounded (aligned C 0 0) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageU : exitCarry (aligned C 0 0).reverse 0=u := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hNextInlet : (18+i)/10=1 := by omega
    have hNextPad : (18+u)%10=8+u := by omega
    have hCExact : paddedScan (aligned C 0 0) 1 0
        (8+exitCarry (aligned C 0 0).reverse 0) 8=
        13::14::0::9::(R++[16]) := by
      simpa only [hX,hG,Nat.reduceAdd,Nat.reduceDiv,hNextInlet,hNextPad,hCImageU]
        using hCut
    have hCState : Terminal16State (C++[10]) 2 :=
      terminal16_normal_step (C++[10]) 6 8
        (by simpa only [hGWord,hX,List.cons_append] using hGState)
        (by decide) (by decide)
    have hCMap : AlignedPaddedState C (13::14::0::9::(R++[16])) 0 0 0 9 8 1 :=
      { source_bounded := hC
        image_bounded := hCImageBound
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned C 0 0).reverse 0,
          by decide,by omega,hCExact⟩ }
    obtain ⟨c,T,w,j,hCWord,hc,hw,hj,hCCell,hTMap⟩ :=
      aligned_padded_normal_step C (14::0::9::(R++[16])) 0 0 0 9 8 1 4
        hCMap (by simp) (by decide) (by decide)
    have hCUpper : c≤12 := by
      have hh := (terminal16_head_bounds (C++[10]) 2 hCState).2
      simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hCValues : c=12 ∧ w=0 := by omega
    obtain ⟨hCValue,hW⟩ := hCValues
    have hTSource : exitCarry T.reverse 0=0 := hTMap.source_reverse.trans hW
    have hTImageBit : exitCarry (aligned T 1 0).reverse 0≤1 :=
      exit_bound (aligned T 1 0).reverse 0 (by decide)
        (fun a ha => hTMap.image_bounded a (List.mem_reverse.mp ha))
    have hForm : aligned C 0 0=4::aligned T 1 0 := by
      simp only [hCWord,hCValue,aligned_cons,hTSource,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hPad : (4+exitCarry (aligned T 1 0).reverse 0)%10=
        4+exitCarry (aligned T 1 0).reverse 0 := by omega
    have hTExact : paddedScan (aligned T 1 0) 0 0
        (4+exitCarry (aligned T 1 0).reverse 0) 8=
        14::0::9::(R++[16]) := by
      have hh := congrArg List.tail hCExact
      simpa only [hForm,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    have hTForward : exitCarry T 1=0 := by
      simpa only [hFWord,hFValue,hGWord,hX,hCWord,hCValue,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hFForward
    have hLiteral : Terminal16State (12::(T++[10])) 2 := by
      simpa only [hCWord,hCValue,List.cons_append] using hCState
    exact ⟨T,by rw [hEWord,hEValue,hFWord,hFValue,hGWord,hX,hCWord,hCValue],
      hTForward,hLiteral,by simpa only [hW] using hTMap,hTExact⟩

#print axioms phase2_u9_source_two_seven_eleven_eight_twelve_cut
end B581PhaseTwoU9SevenElevenEightTwelveCut
end UniformCapLeftTailDynamics
