import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoTwelveTwelveTenCut

/-! The exceptional equal-output phase2 cell retains both exact inlets.
The source10 and target16 borders are unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoTwelveTwelveTenSix

def PhaseTwoSixSourceCases (C D : List Nat) : Prop :=
  (∃ A, C=0::A ∧ Terminal16State (A++[10]) 0 ∧
    AlignedPaddedState A (D++[16]) 0 0 0 0 8 0 ∧
    paddedScan (aligned A 0 0) 0 0
      (exitCarry (aligned A 0 0).reverse 0) 8=D++[16]) ∨
  (∃ A, C=4::A ∧ Terminal16State (A++[10]) 4 ∧
    AlignedPaddedState A (D++[16]) 0 0 0 0 8 1 ∧
    exitCarry (aligned A 0 0).reverse 0=1 ∧
    paddedScan (aligned A 0 0) 1 0 0 8=D++[16])

theorem phase2_six_zero_four_complete_cut
    (C D : List Nat)
    (hState : Terminal16State (C++[10]) 0)
    (hMap : AlignedPaddedState C (6::(D++[16])) 0 0 0 6 8 0)
    (hExact : paddedScan (aligned C 0 0) 1 0
      (5+exitCarry (aligned C 0 0).reverse 0) 8=6::(D++[16])) :
    PhaseTwoSixSourceCases C D := by
  have hCNe : C≠[] := by
    intro hn
    have hh := congrArg List.length hExact
    simp only [hn,padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  obtain ⟨x,A,hWord⟩ : ∃ x A, C=x::A := by
    cases C with
    | nil => exact False.elim (hCNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  have hx : x≤18 := hMap.source_bounded x
    (by rw [hWord]; exact List.mem_cons_self)
  have hA : bounded A := fun a ha => hMap.source_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  let g := x%10+(x+s)%10
  let F := aligned A (x/10) 0
  have hForm : aligned C 0 0=g::F := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,F,s]
  have hg : g≤18 := hMap.image_bounded g
    (by rw [hForm]; exact List.mem_cons_self)
  have hF : bounded F := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry F.reverse 0
  have hu : u≤1 := exit_bound F.reverse 0 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hSourceCell : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  have hConsScan :
      ((g+1)%10+(5+(g+u)/10))::
        paddedScan F ((g+1)/10) 0 ((g+u)%10) 8=6::(D++[16]) := by
    simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,u]
      using hExact
  have hHead := (List.cons.inj hConsScan).1
  have hGDef : g=x%10+(x+s)%10 := rfl
  have hCases : g=0 ∨ (g=9 ∧ u=1) := by omega
  unfold PhaseTwoSixSourceCases
  rcases hCases with hZero | ⟨hNine,hOne⟩
  · have hX : x=0 := by omega
    have hS : s=0 := by omega
    have hFWord : F=aligned A 0 0 := by
      simp only [F,hX,Nat.reduceDiv]
    have hAImage : bounded (aligned A 0 0) := by
      simpa only [hFWord] using hF
    have hASource : exitCarry A.reverse 0=0 := hS
    have hAState : Terminal16State (A++[10]) 0 :=
      terminal16_normal_step (A++[10]) 0 0
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hUMod : u%10=u := by omega
    have hAExactF : paddedScan F 0 0 u 8=D++[16] := by
      have hh := (List.cons.inj hConsScan).2
      simpa only [hZero,Nat.reduceAdd,Nat.reduceDiv,Nat.zero_add,hUMod] using hh
    have hAExact : paddedScan (aligned A 0 0) 0 0
        (exitCarry (aligned A 0 0).reverse 0) 8=D++[16] := by
      simpa only [u,hFWord] using hAExactF
    have hAMap : AlignedPaddedState A (D++[16]) 0 0 0 0 8 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hASource
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry (aligned A 0 0).reverse 0,
          by decide,by omega,hAExact⟩ }
    exact Or.inl ⟨A,by simpa only [hX] using hWord,hAState,hAMap,hAExact⟩
  · have hX : x=4 := by omega
    have hS : s=1 := by omega
    have hFWord : F=aligned A 0 0 := by
      simp only [F,hX,Nat.reduceDiv]
    have hAImage : bounded (aligned A 0 0) := by
      simpa only [hFWord] using hF
    have hASource : exitCarry A.reverse 0=1 := hS
    have hAImageReverse : exitCarry (aligned A 0 0).reverse 0=1 := by
      simpa only [u,hFWord] using hOne
    have hAState : Terminal16State (A++[10]) 4 :=
      terminal16_normal_step (A++[10]) 0 4
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hAExactF : paddedScan F 1 0 0 8=D++[16] := by
      have hh := (List.cons.inj hConsScan).2
      simpa only [hNine,hOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    have hAExact : paddedScan (aligned A 0 0) 1 0 0 8=D++[16] := by
      simpa only [hFWord] using hAExactF
    have hAMap : AlignedPaddedState A (D++[16]) 0 0 0 0 8 1 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hASource
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hAExact⟩ }
    exact Or.inr ⟨A,by simpa only [hX] using hWord,
      hAState,hAMap,hAImageReverse,hAExact⟩

#print axioms phase2_six_zero_four_complete_cut
end B581PhaseTwoTwelveTwelveTenSix
end UniformCapLeftTailDynamics
