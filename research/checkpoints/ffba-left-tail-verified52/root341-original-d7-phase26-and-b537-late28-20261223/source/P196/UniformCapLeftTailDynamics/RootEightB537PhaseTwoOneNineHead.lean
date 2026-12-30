import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! The positive terminal1 phase2 source at target12,10/14
has exact prefix9,10 or9,12. Both following source ports are1;
the complete remaining low1 map and literal[10] terminal remain.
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
namespace B537PhaseTwoOneNineHead

def OnePositiveTwelveCases (X R : List Nat) (d : Nat) : Prop :=
  ∃ D, bounded D ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) ∧
    exitCarry D.reverse 0=1 ∧
    ((d=10 ∧ X=9::10::D ∧ Terminal16State (D++[10]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R) ∨
     (d=14 ∧ X=9::12::D ∧ Terminal16State (D++[10]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R))

theorem phase2_one_positive_twelve_next
    (X R : List Nat) (d : Nat) (hd : d=10 ∨ d=14)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
        12::d::R) : OnePositiveTwelveCases X R d := by
  have hStart : AlignedPaddedState X (12::d::R) 0 0 0 3 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,U,s,g,u,i,hShape,hx,hs,hg,hu,hi,hU,hUr,hSource,hCell,
    hUImage,hImagePort,hForms,hCut⟩ :=
    aligned_padded_nine_step X (d::R) 0 0 0 3 8 1 hStart
      (by intro he; cases he)
  have hUpper : x≤11 := by
    have hh := (terminal16_head_bounds (X++[10]) 1 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have hNine : g=9 ∧ i=0 ∧ u=0 := by
    rcases hForms with hNine | hgEighteen
    · exact hNine
    · omega
  have hxNine : x=9 := by omega
  have hsOne : s=1 := by omega
  have hLow : (x+0)/10=0 := by omega
  have hUR : exitCarry U.reverse 0=1 := hUr.trans hsOne
  have hUI : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 0) := by
    simpa only [hLow] using hUImage
  have hUImageZero : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 0).reverse 0=0 := by
    simpa only [hLow,hNine.2.2] using hImagePort
  have hLiteral : Terminal16State (9::(U++[10])) 1 := by
    simpa only [hShape,hxNine,List.cons_append] using hTerminal
  have hUTerminal : Terminal16State (U++[10]) 8 :=
    terminal16_normal_step (U++[10]) 1 9 hLiteral (by decide) (by decide)
  have hUMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned U 0 0) 0 0 9 8=d::R := by
    simpa only [hLow,hNine.1,hNine.2.1,hNine.2.2,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
  have hUne : U≠[] := by
    intro hNil
    simp only [hNil,List.reverse_nil,exitCarry] at hUR
  obtain ⟨y,D,hUWord⟩ := List.exists_cons_of_ne_nil hUne
  have hD : bounded D := fun a ha => hU a
    (by rw [hUWord]; exact List.mem_cons_of_mem y ha)
  let v := exitCarry D.reverse 0
  have hv : v≤1 := exit_bound D.reverse 0 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  have hSource2 : (y+v)/10=1 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,v] using hUR
  let q := y%10+(y+v)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned D (y/10) 0
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned U 0 0=q::H := by
    simp only [hUWord,aligned_cons,Nat.add_zero,q,H,v]
  have hH : bounded H := fun a ha => hUI a
    (by rw [hAlign]; exact List.mem_cons_of_mem q ha)
  let w := exitCarry H.reverse 0
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hZero : (q+w)/10=0 := by
    simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,w] using hUImageZero
  have hHead : q%10+9=d := by
    have hh := congrArg (fun xs : List Nat => xs.headD 0) hUMap
    simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hh
  have hPair : v=1 ∧ ((d=10 ∧ y=10) ∨ (d=14 ∧ y=12)) := by
    dsimp [q] at hZero hHead
    rcases hd with hd | hd <;> omega
  have hLow2 : y/10=1 := by
    rcases hPair.2 with hCase | hCase <;> omega
  have hDImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) := by
    simpa only [H,hLow2] using hH
  have hDr : exitCarry D.reverse 0=1 := hPair.1
  have hCut2 : paddedScan H (q/10) 0 ((q+w)%10) 8=R := by
    have hh := congrArg List.tail hUMap
    simpa only [hAlign,padded_scan_cons,Nat.add_zero,w,List.tail_cons] using hh
  rcases hPair.2 with ⟨hdTen,hyTen⟩ | ⟨hdFourteen,hyTwelve⟩
  · have hTen : Terminal16State (10::(D++[10])) 8 := by
      simpa only [hUWord,hyTen,List.cons_append] using hUTerminal
    have hDTerminal : Terminal16State (D++[10]) 2 :=
      terminal16_normal_step (D++[10]) 8 10 hTen (by decide) (by decide)
    have hQValue : q=1 := by dsimp [q]; omega
    have hOut : q/10=0 := by omega
    have hPad : (q+w)%10=1+w := by omega
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R := by
      have hh : paddedScan H 0 0 (1+w) 8=R := by
        simpa only [hOut,hPad] using hCut2
      simpa only [w,H,hLow2] using hh
    have hWord : X=9::10::D := by rw [hShape,hxNine,hUWord,hyTen]
    exact ⟨D,hD,hDImage,hDr,Or.inl ⟨hdTen,hWord,hDTerminal,hTail⟩⟩
  · have hTwelve : Terminal16State (12::(D++[10])) 8 := by
      simpa only [hUWord,hyTwelve,List.cons_append] using hUTerminal
    have hDTerminal : Terminal16State (D++[10]) 4 :=
      terminal16_normal_step (D++[10]) 8 12 hTwelve (by decide) (by decide)
    have hQValue : q=5 := by dsimp [q]; omega
    have hOut : q/10=0 := by omega
    have hPad : (q+w)%10=5+w := by omega
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0) 8=R := by
      have hh : paddedScan H 0 0 (5+w) 8=R := by
        simpa only [hOut,hPad] using hCut2
      simpa only [w,H,hLow2] using hh
    have hWord : X=9::12::D := by rw [hShape,hxNine,hUWord,hyTwelve]
    exact ⟨D,hD,hDImage,hDr,Or.inr ⟨hdFourteen,hWord,hDTerminal,hTail⟩⟩

#print axioms phase2_one_positive_twelve_next
end B537PhaseTwoOneNineHead
end UniformCapLeftTailDynamics
