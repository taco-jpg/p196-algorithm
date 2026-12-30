import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME U9 phase12 source9,9 forces target15,18. Its original
phase14 zero-pad map then fixes the B-tail prefix1,10+s and the original
phase16 image port0. Source/image carries and literal borders stay separate.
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
namespace B581U9PhaseTwelveFourteenTransport

theorem phase12_double_nine_complete_cut
    (J T : List Nat)
    (hJReverse : exitCarry J.reverse 1=0)
    (hJState : Terminal16State ((9::9::J)++[10,13]) 1)
    (hMap : AlignedPaddedState (9::9::J) (T++[4]) 0 1 0 6 2 0)
    (hTState : Terminal16State (T++[4,10]) 6) :
    ∃ L, T=15::18::L ∧
      Terminal16State (J++[10,13]) 1 ∧
      Terminal16State (L++[4,10]) 9 ∧
      AlignedPaddedState J (L++[4]) 0 1 0 9 2 0 ∧
      paddedScan (aligned J 0 1) 1 0
        (8+exitCarry (aligned J 0 1).reverse 0) 2=L++[4] := by
  have hJ : bounded J := fun a ha => hMap.source_bounded a
    (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 ha))
  let G := aligned J 0 1
  have hForm : aligned (9::9::J) 0 1=18::18::G := by
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hJReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem 18 (List.mem_cons_of_mem 18 ha))
  have hGBit : exitCarry G.reverse 0≤1 :=
    exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImageReverse : exitCarry (aligned (9::9::J) 0 1).reverse 0=1 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry]
    omega
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  have hBalanceSeven : p+i=7 := by
    simpa only [hImageReverse,Nat.reduceAdd] using hBalance
  have hFirstHead : (18+i)%10+p=15 := by omega
  have hFirstForward : (18+i)/10=1 := by omega
  have hFirstPad : (18+exitCarry (18::G).reverse 0)%10=9 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hSecondPad : (18+exitCarry G.reverse 0)%10=
      8+exitCarry G.reverse 0 := by omega
  have hFull : 15::18::paddedScan G 1 0
      (8+exitCarry G.reverse 0) 2=T++[4] := by
    simpa only [hForm,padded_scan_cons,hFirstHead,hFirstForward,hFirstPad,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hSecondPad] using hScan
  obtain ⟨L,hWord,hTail⟩ :
      ∃ L, T=15::18::L ∧
        paddedScan G 1 0 (8+exitCarry G.reverse 0) 2=L++[4] := by
    cases T with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons t R =>
      change 15::18::paddedScan G 1 0 (8+exitCarry G.reverse 0) 2=
        t::(R++[4]) at hFull
      have hFirst : 15=t := (List.cons.inj hFull).1
      have hRest : 18::paddedScan G 1 0 (8+exitCarry G.reverse 0) 2=R++[4] :=
        (List.cons.inj hFull).2
      cases R with
      | nil =>
        have hh := congrArg (fun W : List Nat => W.headD 0) hRest
        simp only [List.nil_append,List.headD_cons] at hh
        omega
      | cons r L =>
        change 18::paddedScan G 1 0 (8+exitCarry G.reverse 0) 2=
          r::(L++[4]) at hRest
        have hSecond : 18=r := (List.cons.inj hRest).1
        exact ⟨L,by simp only [←hFirst,←hSecond],(List.cons.inj hRest).2⟩
  have hJStateEight : Terminal16State (9::(J++[10,13])) 8 :=
    terminal16_normal_step (9::(J++[10,13])) 1 9
      (by simpa only [List.cons_append] using hJState) (by decide) (by decide)
  have hJStateOne : Terminal16State (J++[10,13]) 1 :=
    terminal16_normal_step (J++[10,13]) 8 9 hJStateEight (by decide) (by decide)
  have hTStateNine : Terminal16State (18::(L++[4,10])) 9 :=
    terminal16_normal_step (18::(L++[4,10])) 6 15
      (by simpa only [hWord,List.cons_append] using hTState) (by decide) (by decide)
  have hLState : Terminal16State (L++[4,10]) 9 :=
    terminal16_normal_step (L++[4,10]) 9 18 hTStateNine (by decide) (by decide)
  have hFrame : AlignedPaddedState J (L++[4]) 0 1 0 9 2 0 :=
    { source_bounded := hJ
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hJReverse
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry G.reverse 0,by decide,by dsimp only [G]; omega,hTail⟩ }
  exact ⟨L,hWord,hJStateOne,hLState,hFrame,hTail⟩

theorem phase14_fifteen_eighteen_complete_cut
    (L W : List Nat)
    (hL : bounded L)
    (hImage14 : bounded (aligned (15::18::L) 0 0))
    (hW : bounded W)
    (hImage16 : bounded (aligned (9::W) 1 1))
    (hExact : paddedScan (aligned (15::18::L) 0 0) 0 0 0 8=W++[16]) :
    ∃ M, W=1::(10+exitCarry L.reverse 0)::M ∧
      bounded M ∧ exitCarry L.reverse 0≤1 ∧
      AlignedPaddedState L (M++[16]) 1 0 0
        (8+exitCarry L.reverse 0) 8 (exitCarry L.reverse 0) ∧
      paddedScan (aligned L 1 0) 1 0
        (7+exitCarry L.reverse 0+exitCarry (aligned L 1 0).reverse 0) 8=M++[16] ∧
      exitCarry (aligned (9::W) 1 1).reverse 1=0 := by
  let s := exitCarry L.reverse 0
  have hs : s≤1 := exit_bound L.reverse 0 (by decide)
    (fun a ha => hL a (List.mem_reverse.mp ha))
  let G := aligned L 1 0
  have hSourceEighteen : exitCarry (18::L).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (18+s)/10=1
    omega
  have hSecondAlignedHead : (18+1)%10+(18+s)%10=17+s := by omega
  have hFormEighteen : aligned (18::L) 1 0=(17+s)::G := by
    simpa only [aligned_cons,s,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun a : Nat => a::G) hSecondAlignedHead
  have hForm : aligned (15::18::L) 0 0=11::(17+s)::G := by
    rw [aligned_cons,hSourceEighteen]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun A : List Nat => 11::A) hFormEighteen
  have hG : bounded G := fun a ha => hImage14 a
    (by rw [hForm]; exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem (17+s) ha))
  have hGBit : exitCarry G.reverse 0≤1 :=
    exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
  have hFirstPad : (11+exitCarry ((17+s)::G).reverse 0)%10=2 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have hSecondHead : (17+s+1)%10+2=10+s := by omega
  have hSecondForward : (17+s+1)/10=1 := by omega
  have hSecondPad : (17+s+exitCarry G.reverse 0)%10=
      7+s+exitCarry G.reverse 0 := by omega
  have hFull : 1::(10+s)::paddedScan G 1 0
      (7+s+exitCarry G.reverse 0) 8=W++[16] := by
    simpa only [hForm,padded_scan_cons,hFirstPad,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,hSecondHead,hSecondForward,hSecondPad] using hExact
  obtain ⟨M,hWord,hTail⟩ :
      ∃ M, W=1::(10+s)::M ∧
        paddedScan G 1 0 (7+s+exitCarry G.reverse 0) 8=M++[16] := by
    cases W with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hFull
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons w R =>
      change 1::(10+s)::paddedScan G 1 0 (7+s+exitCarry G.reverse 0) 8=
        w::(R++[16]) at hFull
      have hFirst : 1=w := (List.cons.inj hFull).1
      have hRest : (10+s)::paddedScan G 1 0 (7+s+exitCarry G.reverse 0) 8=
          R++[16] := (List.cons.inj hFull).2
      cases R with
      | nil =>
        have hh := congrArg (fun X : List Nat => X.headD 0) hRest
        simp only [List.nil_append,List.headD_cons] at hh
        omega
      | cons r M =>
        change (10+s)::paddedScan G 1 0 (7+s+exitCarry G.reverse 0) 8=
          r::(M++[16]) at hRest
        have hSecond : 10+s=r := (List.cons.inj hRest).1
        exact ⟨M,by simp only [←hFirst,←hSecond],(List.cons.inj hRest).2⟩
  have hM : bounded M := fun a ha => hW a
    (by rw [hWord]; exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem (10+s) ha))
  have hMBit : exitCarry M.reverse 1≤1 :=
    exit_bound M.reverse 1 (by decide)
      (fun a ha => hM a (List.mem_reverse.mp ha))
  let Y := (10+s)::M
  have hYReverse : exitCarry Y.reverse 1=1 := by
    simp only [Y,List.reverse_cons,exit_append,exitCarry]
    omega
  have hWWord : W=1::Y := hWord
  have hWReverse : exitCarry W.reverse 1=0 := by
    simp only [hWWord,List.reverse_cons,exit_append,exitCarry,hYReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hWForm : aligned W 1 1=4::aligned Y 0 1 := by
    simp only [hWWord,aligned_cons,hYReverse,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hPhase16Form : aligned (9::W) 1 1=9::4::aligned Y 0 1 := by
    rw [aligned_cons,hWReverse]
    simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using congrArg (fun A : List Nat => 9::A) hWForm
  have hYImage : bounded (aligned Y 0 1) := fun a ha => hImage16 a
    (by rw [hPhase16Form]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 4 ha))
  have hYImageBit : exitCarry (aligned Y 0 1).reverse 1≤1 :=
    exit_bound (aligned Y 0 1).reverse 1 (by decide)
      (fun a ha => hYImage a (List.mem_reverse.mp ha))
  have hPhase16Zero : exitCarry (aligned (9::W) 1 1).reverse 1=0 := by
    simp only [hPhase16Form,List.reverse_cons,exit_append,exitCarry]
    omega
  have hFrame : AlignedPaddedState L (M++[16]) 1 0 0 (8+s) 8 s :=
    { source_bounded := hL
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,7+s+exitCarry G.reverse 0,by decide,
        by dsimp only [G]; omega,hTail⟩ }
  exact ⟨M,hWord,hM,hs,hFrame,hTail,hPhase16Zero⟩

#print axioms phase12_double_nine_complete_cut
#print axioms phase14_fifteen_eighteen_complete_cut
end B581U9PhaseTwelveFourteenTransport
end UniformCapLeftTailDynamics
