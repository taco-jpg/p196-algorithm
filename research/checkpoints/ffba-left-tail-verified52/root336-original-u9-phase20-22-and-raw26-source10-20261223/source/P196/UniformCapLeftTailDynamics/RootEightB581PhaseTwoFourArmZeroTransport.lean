import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoTwelveTwelveTenSix

/-! The phase2 source-four arm fixes the next actual source9 and target0.
The complete residual map, source10 and target16 remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoFourArmZeroTransport

theorem phase2_terminal_four_positive_zero_transport
    (A D : List Nat)
    (hState : Terminal16State (A++[10]) 4)
    (hMap : AlignedPaddedState A (D++[16]) 0 0 0 0 8 1)
    (hImageReverse : exitCarry (aligned A 0 0).reverse 0=1)
    (hExact : paddedScan (aligned A 0 0) 1 0 0 8=D++[16]) :
    ∃ E F, A=9::E ∧ D=0::F ∧ Terminal16State (E++[10]) 5 ∧
      AlignedPaddedState E (F++[16]) 0 0 0 0 8 1 ∧
      exitCarry (aligned E 0 0).reverse 0=1 ∧
      paddedScan (aligned E 0 0) 1 0 0 8=F++[16] := by
  have hANe : A≠[] := by
    intro hn
    have hh := hMap.source_reverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨a,E,hWord⟩ : ∃ a E, A=a::E := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a E => exact ⟨a,E,rfl⟩
  have hUpper : a≤14 := by
    have hh := (terminal16_head_bounds (A++[10]) 4 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hE : bounded E := fun x hx => hMap.source_bounded x
    (by rw [hWord]; exact List.mem_cons_of_mem a hx)
  let s := exitCarry E.reverse 0
  have hs : s≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  let g := a%10+(a+s)%10
  let G := aligned E (a/10) 0
  have hForm : aligned A 0 0=g::G := by
    simp only [hWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun x hx => hMap.image_bounded x
    (by rw [hForm]; exact List.mem_cons_of_mem g hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hSourceCell : (a+s)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  have hImageCell : (g+u)/10=1 := by
    simpa only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      using hImageReverse
  have hGDef : g=a%10+(a+s)%10 := rfl
  have hCases : (a=9 ∧ s=1) ∨ (a=14 ∧ s=1) := by omega
  have hGood : a=9 ∧ s=1 := by
    rcases hCases with hGood | ⟨hFourteen,hOne⟩
    · exact hGood
    · have hExcess : Terminal16State (14::(E++[10])) 4 := by
        simpa only [hWord,hFourteen,List.cons_append] using hState
      exact False.elim
        (phase8_excess_four_positive_zero_impossible E hE hExcess hOne)
  obtain ⟨hNine,hOne⟩ := hGood
  have hGNine : g=9 := by
    simp only [g,hNine,hOne,Nat.reduceAdd,Nat.reduceMod]
  have hUOne : u=1 := by omega
  have hGWord : G=aligned E 0 0 := by
    simp only [G,hNine,Nat.reduceDiv]
  have hEImage : bounded (aligned E 0 0) := by
    simpa only [hGWord] using hG
  have hEReverse : exitCarry E.reverse 0=1 := hOne
  have hEImageReverse : exitCarry (aligned E 0 0).reverse 0=1 := by
    simpa only [u,hGWord] using hUOne
  have hEState : Terminal16State (E++[10]) 5 :=
    terminal16_normal_step (E++[10]) 4 9
      (by simpa only [hWord,hNine,List.cons_append] using hState)
      (by decide) (by decide)
  have hCutG : 0::paddedScan G 1 0 0 8=D++[16] := by
    have hh : ((g+1)%10+0)::
        paddedScan G ((g+1)/10) 0 ((g+u)%10) 8=D++[16] := by
      simpa only [hForm,padded_scan_cons,u] using hExact
    simpa only [hGNine,hUOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hDNe : D≠[] := by
    intro hn
    have hh := congrArg (fun L : List Nat => L.headD 0) hCutG
    simp only [hn,List.nil_append,List.headD_cons] at hh
    omega
  obtain ⟨d,F,hDWord⟩ : ∃ d F, D=d::F := by
    cases D with
    | nil => exact False.elim (hDNe rfl)
    | cons d F => exact ⟨d,F,rfl⟩
  have hCut : 0::paddedScan G 1 0 0 8=d::(F++[16]) := by
    simpa only [hDWord,List.cons_append] using hCutG
  have hDZero : d=0 := (List.cons.inj hCut).1.symm
  have hEExact : paddedScan (aligned E 0 0) 1 0 0 8=F++[16] := by
    simpa only [hGWord] using (List.cons.inj hCut).2
  have hEMap : AlignedPaddedState E (F++[16]) 0 0 0 0 8 1 :=
    { source_bounded := hE
      image_bounded := hEImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hEReverse
      source_reverse_bit := by decide
      scan := ⟨1,0,by decide,by omega,hEExact⟩ }
  exact ⟨E,F,by simpa only [hNine] using hWord,
    by simpa only [hDZero] using hDWord,hEState,hEMap,hEImageReverse,hEExact⟩

#print axioms phase2_terminal_four_positive_zero_transport
end B581PhaseTwoFourArmZeroTransport
end UniformCapLeftTailDynamics
