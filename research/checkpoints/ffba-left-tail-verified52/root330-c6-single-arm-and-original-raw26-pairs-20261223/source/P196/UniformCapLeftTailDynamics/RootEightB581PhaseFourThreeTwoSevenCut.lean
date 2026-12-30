import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Complete phase4 predecessor of the actual Q5 prefix3,2,7.
The terminal13 excess marker and original final10 target are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates PhaseThreeFiveSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourThreeTwoSevenCut

structure PhaseFourThreeTwoSevenResidual (G V : List Nat) : Prop where
  terminal_excess : Terminal16State (13::G) 3
  aligned_map : AlignedPaddedState G (V++[10]) 1 1 1 7 4 0
  complete_scan : paddedScan (aligned G 1 1) 0 1
    (7+exitCarry (aligned G 1 1).reverse 1) 4=V++[10]

theorem three_five_three_two_seven_complete_cut
    (Q : Nat → List Nat) (V : List Nat)
    (hThree : ThreeFiveSameWordData Q)
    (hQ5 : Q 5=3::2::7::V) :
    ∃ G, Q 3=10::9::13::G ∧ PhaseFourThreeTwoSevenResidual G V := by
  have hQ5Head : (Q 5).headD 0=3 := by
    simp only [hQ5,List.headD_cons]
  have hQ3Head : (Q 3).headD 0=10 := by
    rcases hThree.head_rows with ⟨hTen,_⟩ | ⟨_,hSeven⟩
    · exact hTen
    · omega
  have hImage : bounded (aligned (Q 3) 1 1) := by
    simpa only [hThree.alignment] using hThree.four_bounded
  have hExact : paddedScan (aligned (Q 3) 1 1) 0 1
      (1+exitCarry (aligned (Q 3) 1 1).reverse 1) 4=
      3::2::7::(V++[10]) := by
    simpa only [hQ5,List.cons_append] using hThree.same_three_five_map
  have hMap : AlignedPaddedState (Q 3) (3::2::7::(V++[10])) 1 1 1 1 4 1 :=
    { source_bounded := hThree.three_bounded
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hThree.three_reverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry (aligned (Q 3) 1 1).reverse 1,
        by decide,by omega,hExact⟩ }
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step (Q 3) (2::7::(V++[10])) 1 1 1 1 4 1 2
      hMap (by simp) (by decide) (by decide)
  have hX : x=10 := by
    simpa only [hWord,List.headD_cons] using hQ3Head
  have hS : s=1 := by omega
  have hAState : Terminal16State A 6 :=
    terminal16_normal_step A 4 10
      (by simpa only [hWord,hX] using hThree.terminal_three)
      (by decide) (by decide)
  have hAMap : AlignedPaddedState A (2::7::(V++[10])) 1 1 1 2 4 1 := by
    simpa only [hS] using hAfter
  have hAReverse : exitCarry A.reverse 1=1 := hAMap.source_reverse
  have hAForm : aligned (Q 3) 1 1=2::aligned A 1 1 := by
    simp only [hWord,hX,aligned_cons,hAReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAImageBit : exitCarry (aligned A 1 1).reverse 1≤1 :=
    exit_bound _ 1 (by decide)
      (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
  have hAPad : (2+exitCarry (aligned A 1 1).reverse 1)%10=
      2+exitCarry (aligned A 1 1).reverse 1 := by omega
  have hAExact : paddedScan (aligned A 1 1) 0 1
      (2+exitCarry (aligned A 1 1).reverse 1) 4=2::7::(V++[10]) := by
    have hh := congrArg List.tail hExact
    simpa only [hAForm,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hAPad] using hh
  have hANe : A≠[] := by
    intro hn
    have hh := congrArg List.length hAExact
    simp only [hn,padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨y,D,hAWord⟩ : ∃ y D, A=y::D := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons y D => exact ⟨y,D,rfl⟩
  have hy : y≤18 := hAMap.source_bounded y
    (by rw [hAWord]; exact List.mem_cons_self)
  have hD : bounded D := fun a ha => hAMap.source_bounded a
    (by rw [hAWord]; exact List.mem_cons_of_mem y ha)
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  let g := (y+1)%10+(y+r)%10
  let F := aligned D ((y+1)/10) 1
  have hForm : aligned A 1 1=g::F := by
    simp only [hAWord,aligned_cons,g,F,r]
  have hg : g≤18 := hAMap.image_bounded g
    (by rw [hForm]; exact List.mem_cons_self)
  have hF : bounded F := fun a ha => hAMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry F.reverse 1
  have hu : u≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hReverseCell : (y+r)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,r]
      using hAReverse
  have hConsScan :
      (g%10+(2+(g+u)/10))::paddedScan F (g/10) 1 ((g+u)%10) 4=
      2::7::(V++[10]) := by
    simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,u] using hAExact
  have hHead := (List.cons.inj hConsScan).1
  have hGZero : g=0 := by omega
  have hGDef : g=(y+1)%10+(y+r)%10 := rfl
  have hY : y=9 := by omega
  have hR : r=1 := by omega
  have hFWord : F=aligned D 1 1 := by
    simp only [F,hY,Nat.reduceAdd,Nat.reduceDiv]
  have hUMod : u%10=u := by omega
  have hDExactF : paddedScan F 0 1 u 4=7::(V++[10]) := by
    have hh := (List.cons.inj hConsScan).2
    simpa only [hGZero,Nat.zero_add,Nat.reduceDiv,hUMod] using hh
  have hDExact : paddedScan (aligned D 1 1) 0 1
      (exitCarry (aligned D 1 1).reverse 1) 4=7::(V++[10]) := by
    simpa only [u,hFWord] using hDExactF
  have hDImage : bounded (aligned D 1 1) := by
    simpa only [hFWord] using hF
  have hDReverse : exitCarry D.reverse 1=1 := hR
  have hDState : Terminal16State D 3 :=
    terminal16_normal_step D 6 9
      (by simpa only [hAWord,hY] using hAState)
      (by decide) (by decide)
  have hDMap : AlignedPaddedState D (7::(V++[10])) 1 1 1 0 4 1 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDReverse
      source_reverse_bit := by decide
      scan := ⟨0,exitCarry (aligned D 1 1).reverse 1,
        by decide,by omega,hDExact⟩ }
  obtain ⟨z,G,t,j,hDWord,hz,ht,hj,hDCell,hLast⟩ :=
    aligned_padded_normal_step D (V++[10]) 1 1 1 0 4 1 7
      hDMap (by simp) (by decide) (by decide)
  have hUpper : z≤13 := by
    have hh := (terminal16_head_bounds D 3 hDState).2
    simpa only [hDWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hZ : z=13 := by omega
  have hT : t=0 := by omega
  have hGState : Terminal16State (13::G) 3 := by
    simpa only [hDWord,hZ] using hDState
  have hGMap : AlignedPaddedState G (V++[10]) 1 1 1 7 4 0 := by
    simpa only [hT] using hLast
  have hGReverse : exitCarry G.reverse 1=0 := hGMap.source_reverse
  have hDForm : aligned D 1 1=7::aligned G 1 1 := by
    simp only [hDWord,hZ,aligned_cons,hGReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hGImageBit : exitCarry (aligned G 1 1).reverse 1≤1 :=
    exit_bound _ 1 (by decide)
      (fun a ha => hGMap.image_bounded a (List.mem_reverse.mp ha))
  have hGPad : (7+exitCarry (aligned G 1 1).reverse 1)%10=
      7+exitCarry (aligned G 1 1).reverse 1 := by omega
  have hGExact : paddedScan (aligned G 1 1) 0 1
      (7+exitCarry (aligned G 1 1).reverse 1) 4=V++[10] := by
    have hh := congrArg List.tail hDExact
    simpa only [hDForm,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hGPad] using hh
  refine ⟨G,?_,⟨hGState,hGMap,hGExact⟩⟩
  simpa only [hX,hAWord,hY,hDWord,hZ] using hWord

#print axioms three_five_three_two_seven_complete_cut
end B581PhaseFourThreeTwoSevenCut
end UniformCapLeftTailDynamics
