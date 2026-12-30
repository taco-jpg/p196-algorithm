import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The original D7 continuation has F=10::9::K. Its unchanged
phase8 and phase10 maps force E-head2 and J-head5 or6, with complete
residual maps and the original literal borders. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseEightTenCut

theorem phase8_ten_nine_phase10_complete_cut
    (F E J K : List Nat)
    (hFWord : F=10::9::K)
    (hKReverse : exitCarry K.reverse 0=1)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hFExact : paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]))
    (hEState : Terminal16State (E++[16,16]) 2)
    (hEMap : AlignedPaddedState E (J++[10]) 0 1 1 1 4 0)
    (hEExact : paddedScan (aligned E 0 1) 1 1
      (exitCarry (aligned E 0 1).reverse 1) 4=J++[10]) :
    ∃ L R, E=2::L ∧ J=(5+exitCarry L.reverse 1)::R ∧
      exitCarry L.reverse 1≤1 ∧ (J.headD 0=5 ∨ J.headD 0=6) ∧
      bounded L ∧ Terminal16State (L++[16,16]) 0 ∧
      AlignedPaddedState K (L++[16]) 1 0 0 0 8 1 ∧
      paddedScan (aligned K 1 0) 0 0
        (exitCarry (aligned K 1 0).reverse 0) 8=L++[16] ∧
      AlignedPaddedState L (R++[10]) 0 1 1
        (4+exitCarry L.reverse 1) 4 (exitCarry L.reverse 1) ∧
      paddedScan (aligned L 0 1) 0 1
        (4+exitCarry L.reverse 1+exitCarry (aligned L 0 1).reverse 1) 4=
          R++[10] := by
  have hK : bounded K := fun a ha => hFMap.source_bounded a
    (by rw [hFWord]; exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 9 ha))
  let G := aligned K 1 0
  have hNineReverse : exitCarry (9::K).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hKReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hFForm : aligned F 1 0=2::0::G := by
    simp only [hFWord,aligned_cons,hNineReverse,hKReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := fun a ha => hFMap.image_bounded a
    (by rw [hFForm]; exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 0 ha))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hFImage : exitCarry (aligned F 1 0).reverse 0=0 := by
    simp only [hFForm,List.reverse_cons,exit_append,exitCarry]
    change (2+(0+u)/10)/10=0
    omega
  have hFirstPad : (2+exitCarry (0::G).reverse 0)%10=2 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (2+(0+u)/10)%10=2
    omega
  have hSecondPad : (0+exitCarry G.reverse 0)%10=u := by
    change (0+u)%10=u
    omega
  have hFull : 5::2::paddedScan G 0 0 u 8=5::(E++[16]) := by
    rw [hFImage] at hFExact
    simpa only [hFForm,padded_scan_cons,hFirstPad,hSecondPad,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hFExact
  have hEFull : 2::paddedScan G 0 0 u 8=E++[16] :=
    (List.cons.inj hFull).2
  obtain ⟨L,hEWord,hKExact⟩ :
      ∃ L, E=2::L ∧ paddedScan G 0 0 u 8=L++[16] := by
    cases E with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hEFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons e L =>
      change 2::paddedScan G 0 0 u 8=e::(L++[16]) at hEFull
      have he : 2=e := (List.cons.inj hEFull).1
      exact ⟨L,by rw [←he],(List.cons.inj hEFull).2⟩
  have hL : bounded L := fun a ha => hEMap.source_bounded a
    (by rw [hEWord]; exact List.mem_cons_of_mem 2 ha)
  let t := exitCarry L.reverse 1
  have ht : t≤1 := exit_bound L.reverse 1 (by decide)
    (fun a ha => hL a (List.mem_reverse.mp ha))
  let I := aligned L 0 1
  have hEHead : (2+0)%10+(2+t)%10=4+t := by omega
  have hEForm : aligned E 0 1=(4+t)::I := by
    rw [hEWord,aligned_cons]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,I,t] using
      congrArg (fun a : Nat => a::I) hEHead
  have hI : bounded I := fun a ha => hEMap.image_bounded a
    (by rw [hEForm]; exact List.mem_cons_of_mem (4+t) ha)
  let v := exitCarry I.reverse 1
  have hv : v≤1 := exit_bound I.reverse 1 (by decide)
    (fun a ha => hI a (List.mem_reverse.mp ha))
  have hEImage : exitCarry (aligned E 0 1).reverse 1=0 := by
    simp only [hEForm,List.reverse_cons,exit_append,exitCarry]
    change (4+t+v)/10=0
    omega
  have hJHead : (4+t+1)%10+0=5+t := by omega
  have hJForward : (4+t+1)/10=0 := by omega
  have hJPad : (4+t+exitCarry I.reverse 1)%10=4+t+v := by
    change (4+t+v)%10=4+t+v
    omega
  have hJFull : (5+t)::paddedScan I 0 1 (4+t+v) 4=J++[10] := by
    rw [hEImage] at hEExact
    simpa only [hEForm,padded_scan_cons,hJHead,hJForward,hJPad] using hEExact
  obtain ⟨R,hJWord,hLExact⟩ :
      ∃ R, J=(5+t)::R ∧ paddedScan I 0 1 (4+t+v) 4=R++[10] := by
    cases J with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hJFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons j R =>
      change (5+t)::paddedScan I 0 1 (4+t+v) 4=j::(R++[10]) at hJFull
      have hj : 5+t=j := (List.cons.inj hJFull).1
      exact ⟨R,by rw [←hj],(List.cons.inj hJFull).2⟩
  have hJHeads : J.headD 0=5 ∨ J.headD 0=6 := by
    simp only [hJWord,List.headD_cons]
    omega
  have hLState : Terminal16State (L++[16,16]) 0 :=
    terminal16_normal_step (L++[16,16]) 2 2
      (by simpa only [hEWord,List.cons_append] using hEState)
      (by decide) (by decide)
  have hKFrame : AlignedPaddedState K (L++[16]) 1 0 0 0 8 1 :=
    { source_bounded := hK
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hKReverse
      source_reverse_bit := by decide
      scan := ⟨0,u,by decide,by dsimp only [G,u]; omega,hKExact⟩ }
  have hLFrame : AlignedPaddedState L (R++[10]) 0 1 1 (4+t) 4 t :=
    { source_bounded := hL
      image_bounded := hI
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := ht
      scan := ⟨0,4+t+v,by decide,by dsimp only [I,v]; omega,hLExact⟩ }
  exact ⟨L,R,hEWord,hJWord,ht,hJHeads,hL,hLState,hKFrame,hKExact,
    hLFrame,hLExact⟩

#print axioms phase8_ten_nine_phase10_complete_cut
end B581U9SevenPhaseEightTenCut
end UniformCapLeftTailDynamics
