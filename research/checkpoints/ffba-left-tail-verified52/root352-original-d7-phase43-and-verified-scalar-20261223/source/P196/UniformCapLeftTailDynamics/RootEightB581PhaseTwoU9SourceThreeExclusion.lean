import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary
import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary
import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! The source3 arm of the original phase2 source-two map cannot emit
the restricted U9 target10,8,11,13,14,0,9. Every literal source10 and
target16 border, reflected inlet0 and original scan remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedTenBoundary
open AlignedPaddedNineBoundary LowZeroPositiveOuterTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9SourceThreeExclusion

theorem phase2_terminal_eight_fourteen_zero_nine_impossible
    (X R : List Nat)
    (hState : Terminal16State (X++[10]) 8)
    (hMap : AlignedPaddedState X (14::0::9::(R++[16])) 1 0 0 4 8 0) :
    False := by
  obtain ⟨x,T,s,hWord,hx,hs,hT,hReverse,hSource,hNine,
      hImage,hImageOne,hCut⟩ :=
    aligned_padded_ten_step X (0::9::(R++[16])) 1 0 0 4 8 0 hMap (by simp)
  have hLower : 8≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10]) 8 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hValues : x=9 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hTSource : exitCarry T.reverse 0=0 := hReverse.trans hS
  have hTImage : bounded (aligned T 1 0) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImage
  have hTImageOne : exitCarry (aligned T 1 0).reverse 0=1 := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hImageOne
  have hTExact : paddedScan (aligned T 1 0) 0 0 0 8=0::9::(R++[16]) := by
    simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCut
  have hTState : Terminal16State (T++[10]) 1 :=
    terminal16_normal_step (T++[10]) 8 9
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hTNe : T≠[] := by
    intro hNil
    have hh := congrArg List.length hTExact
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hh
    simp only [hNil,List.length_nil,List.length_cons,List.length_append] at hh
    omega
  obtain ⟨t,U,hTWord⟩ : ∃ t U, T=t::U := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons t U => exact ⟨t,U,rfl⟩
  have ht : t≤18 := hT t (by rw [hTWord]; exact List.mem_cons_self)
  have hU : bounded U := fun a ha => hT a
    (by rw [hTWord]; exact List.mem_cons_of_mem t ha)
  let r := exitCarry U.reverse 0
  have hr : r≤1 := exit_bound U.reverse 0 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  let g := (t+1)%10+(t+r)%10
  have hGDef : g=(t+1)%10+(t+r)%10 := rfl
  have hForm : aligned T 1 0=g::aligned U ((t+1)/10) 0 := by
    simp only [hTWord,aligned_cons,g,r]
  have hg : g≤18 := hTImage g (by rw [hForm]; exact List.mem_cons_self)
  have hUImage : bounded (aligned U ((t+1)/10) 0) := fun a ha => hTImage a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry (aligned U ((t+1)/10) 0).reverse 0
  have hu : u≤1 := exit_bound (aligned U ((t+1)/10) 0).reverse 0 (by decide)
    (fun a ha => hUImage a (List.mem_reverse.mp ha))
  have hSourceCell : (t+r)/10=0 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,r] using hTSource
  have hImageCell : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u] using hTImageOne
  have hHead : g%10=0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTExact
    simpa only [hForm,padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
  have hNextValues : t=4 ∧ r=1 ∧ g=10 := by omega
  obtain ⟨hTValue,hR,hG⟩ := hNextValues
  have hUSource : exitCarry U.reverse 0=1 := hR
  have hUImageZero : bounded (aligned U 0 0) := by
    simpa only [hTValue,Nat.reduceAdd,Nat.reduceDiv] using hUImage
  have hUImageBit : exitCarry (aligned U 0 0).reverse 0≤1 :=
    exit_bound (aligned U 0 0).reverse 0 (by decide)
      (fun a ha => hUImageZero a (List.mem_reverse.mp ha))
  have hFormTen : aligned T 1 0=10::aligned U 0 0 := by
    simpa only [hTValue,hG,Nat.reduceAdd,Nat.reduceDiv] using hForm
  have hPad : (10+exitCarry (aligned U 0 0).reverse 0)%10=
      exitCarry (aligned U 0 0).reverse 0 := by omega
  have hUExact : paddedScan (aligned U 0 0) 1 0
      (exitCarry (aligned U 0 0).reverse 0) 8=9::(R++[16]) := by
    have hh := congrArg List.tail hTExact
    simpa only [hFormTen,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
  have hUState : Terminal16State (U++[10]) 3 :=
    terminal16_normal_step (U++[10]) 1 4
      (by simpa only [hTWord,hTValue,List.cons_append] using hTState)
      (by decide) (by decide)
  have hUMap : AlignedPaddedState U (9::(R++[16])) 0 0 0 1 8 1 :=
    { source_bounded := hU
      image_bounded := hUImageZero
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hUSource
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry (aligned U 0 0).reverse 0,by decide,by omega,hUExact⟩ }
  obtain ⟨a,V,v,k,hUWord,ha,hv,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step U (R++[16]) 0 0 0 1 8 1 8
      hUMap (by simp) (by decide) (by decide)
  have hUpper : a≤13 := by
    have hh := (terminal16_head_bounds (U++[10]) 3 hUState).2
    simpa only [hUWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  omega

theorem phase2_terminal_zero_eleven_thirteen_fourteen_zero_nine_impossible
    (X R : List Nat)
    (hState : Terminal16State (X++[10]) 0)
    (hMap : AlignedPaddedState X (11::13::14::0::9::(R++[16])) 0 0 0 2 8 0) :
    False := by
  obtain ⟨x,C,s,g,u,i,hWord,hx,hs,hg,hu,hi,hC,hCReverse,hSource,hGDef,
      hCImage,hCImageReverse,hBoundary,hCut⟩ :=
    aligned_padded_nine_step X (13::14::0::9::(R++[16])) 0 0 0 2 8 0
      hMap (by simp)
  have hCases : (x=4 ∧ s=1 ∧ g=9 ∧ u=0 ∧ i=0) ∨
      (x=9 ∧ s=0 ∧ g=18) := by
    rcases hBoundary with ⟨hNine,hI,hU⟩ | hEighteen <;> omega
  rcases hCases with ⟨hX,hS,hG,hU,hI⟩ | ⟨hX,hS,hG⟩
  · have hCSource : exitCarry C.reverse 0=1 := hCReverse.trans hS
    have hCImageZero : bounded (aligned C 0 0) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImagePort : exitCarry (aligned C 0 0).reverse 0=0 := by
      simpa only [hX,hU,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hCExact : paddedScan (aligned C 0 0) 0 0 9 8=
        13::14::0::9::(R++[16]) := by
      simpa only [hX,hG,hU,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        using hCut
    have hCState : Terminal16State (C++[10]) 4 :=
      terminal16_normal_step (C++[10]) 0 4
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hCMap : AlignedPaddedState C (13::14::0::9::(R++[16])) 0 0 0 9 8 1 :=
      { source_bounded := hC
        image_bounded := hCImageZero
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by simp only [hCImagePort,Nat.add_zero],hCExact⟩ }
    obtain ⟨c,D,r,k,hCWord,hc,hr,hk,hCell,hDMap⟩ :=
      aligned_padded_normal_step C (14::0::9::(R++[16])) 0 0 0 9 8 1 4
        hCMap (by simp) (by decide) (by decide)
    have hUpper : c≤14 := by
      have hh := (terminal16_head_bounds (C++[10]) 4 hCState).2
      simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hValues : c=12 ∧ r=0 := by omega
    obtain ⟨hCValue,hR⟩ := hValues
    have hDState : Terminal16State (D++[10]) 8 :=
      terminal16_normal_step (D++[10]) 4 12
        (by simpa only [hCWord,hCValue,List.cons_append] using hCState)
        (by decide) (by decide)
    exact phase2_terminal_eight_fourteen_zero_nine_impossible D R hDState
      (by simpa only [hR] using hDMap)
  · have hCSource : exitCarry C.reverse 0=0 := hCReverse.trans hS
    have hCImageZero : bounded (aligned C 0 0) := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImage
    have hCImageU : exitCarry (aligned C 0 0).reverse 0=u := by
      simpa only [hX,Nat.reduceAdd,Nat.reduceDiv] using hCImageReverse
    have hForward : (18+i)/10=1 := by omega
    have hPad : (18+u)%10=8+u := by omega
    have hCExact : paddedScan (aligned C 0 0) 1 0
        (8+exitCarry (aligned C 0 0).reverse 0) 8=
        13::14::0::9::(R++[16]) := by
      simpa only [hX,hG,Nat.reduceAdd,Nat.reduceDiv,hForward,hPad,hCImageU]
        using hCut
    have hCState : Terminal16State (C++[10]) 9 :=
      terminal16_normal_step (C++[10]) 0 9
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hCMap : AlignedPaddedState C (13::14::0::9::(R++[16])) 0 0 0 9 8 0 :=
      { source_bounded := hC
        image_bounded := hCImageZero
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hCSource
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned C 0 0).reverse 0,
          by decide,by omega,hCExact⟩ }
    obtain ⟨c,D,r,k,hCWord,hc,hr,hk,hCell,hDMap⟩ :=
      aligned_padded_normal_step C (14::0::9::(R++[16])) 0 0 0 9 8 0 4
        hCMap (by simp) (by decide) (by decide)
    have hLower : 9≤c+1 := by
      have hh := (terminal16_head_bounds (C++[10]) 9 hCState).1
      simpa only [hCWord,List.cons_append,List.headD_cons] using hh
    omega

theorem phase2_terminal_one_eight_eleven_thirteen_fourteen_zero_nine_impossible
    (F R : List Nat)
    (hState : Terminal16State (F++[10]) 1)
    (hMap : AlignedPaddedState F (8::11::13::14::0::9::(R++[16])) 0 0 0 6 8 0)
    (hExact : paddedScan (aligned F 0 0) 0 0
      (6+exitCarry (aligned F 0 0).reverse 0) 8=
      8::11::13::14::0::9::(R++[16])) :
    False := by
  obtain ⟨x,G,s,k,hWord,hx,hs,hk,hCell,hGMap⟩ :=
    aligned_padded_normal_step F (11::13::14::0::9::(R++[16])) 0 0 0 6 8 0 2
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=1 ∧ s=0) ∨ (x=5 ∧ s=1) := by omega
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hGState : Terminal16State (G++[10]) 0 :=
      terminal16_normal_step (G++[10]) 1 1
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    exact phase2_terminal_zero_eleven_thirteen_fourteen_zero_nine_impossible
      G R hGState (by simpa only [hS] using hGMap)
  · have hGSource : exitCarry G.reverse 0=1 := hGMap.source_reverse.trans hS
    have hImageBit : exitCarry (aligned G 0 0).reverse 0≤1 :=
      exit_bound (aligned G 0 0).reverse 0 (by decide)
        (fun a ha => hGMap.image_bounded a (List.mem_reverse.mp ha))
    have hForm : aligned F 0 0=11::aligned G 0 0 := by
      simp only [hWord,hX,aligned_cons,hGSource,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod]
    have hPad : (11+exitCarry (aligned G 0 0).reverse 0)%10=
        1+exitCarry (aligned G 0 0).reverse 0 := by omega
    have hGExact : paddedScan (aligned G 0 0) 1 0
        (1+exitCarry (aligned G 0 0).reverse 0) 8=
        11::13::14::0::9::(R++[16]) := by
      have hh := congrArg List.tail hExact
      simpa only [hForm,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using hh
    exact low_zero_positive_source_outer_one_ten_impossible
      G (13::14::0::9::(R++[16])) 0 0 1 8
      (by decide) (by decide) (by simp)
      hGMap.source_bounded hGMap.image_bounded hGSource hGExact

#print axioms phase2_terminal_eight_fourteen_zero_nine_impossible
#print axioms phase2_terminal_zero_eleven_thirteen_fourteen_zero_nine_impossible
#print axioms phase2_terminal_one_eight_eleven_thirteen_fourteen_zero_nine_impossible
end B581PhaseTwoU9SourceThreeExclusion
end UniformCapLeftTailDynamics
