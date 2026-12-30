import P196.UniformCapLeftTailDynamics.RootEightB581Row107ZeroSixCut

/-! Original H0/U4 next SAME F/C/Y coupling.
The F9/C10 border retains its zero-pad scan and image reverse1 directly;
no natural AlignedPaddedState is fabricated for that negative balance.
All nonempty tails are derived from the original complete maps.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581Row107ZeroSixCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107ZeroFourNextCut

def PhaseEightZeroFourHeadData (F C : List Nat) : Prop :=
  (∃ A B, F=8::A ∧ C=9::B ∧ A≠[] ∧
    Terminal16State (A++[10]) 0 ∧
    Terminal16State (B++[16,16]) 9 ∧ exitCarry B.reverse 1=1 ∧
    AlignedPaddedState A (B++[16]) 0 0 0 9 8 1 ∧
    paddedScan (aligned A 0 0) 1 0
      (8+exitCarry (aligned A 0 0).reverse 0) 8=B++[16]) ∨
  (∃ A B, F=9::A ∧ C=9::B ∧ A≠[] ∧
    Terminal16State (A++[10]) 1 ∧
    Terminal16State (B++[16,16]) 9 ∧ exitCarry B.reverse 1=1 ∧
    AlignedPaddedState A (B++[16]) 1 0 0 9 8 0 ∧
    exitCarry (aligned A 1 0).reverse 0=0 ∧
    paddedScan (aligned A 1 0) 0 0 9 8=B++[16]) ∨
  (∃ A B, F=9::A ∧ C=10::B ∧ A≠[] ∧
    Terminal16State (A++[10]) 1 ∧
    Terminal16State ((10::B)++[16,16]) 0 ∧
    bounded A ∧ bounded (aligned A 1 0) ∧
    exitCarry A.reverse 0=0 ∧ exitCarry (aligned A 1 0).reverse 0=1 ∧
    paddedScan (aligned A 1 0) 0 0 0 8=B++[16])

theorem phase8_phase10_zero_four_first_heads
    (F C D : List Nat)
    (hFState : Terminal16State (F++[10]) 8)
    (hFData : AlignedPaddedState F (C++[16]) 1 0 0 0 8 0)
    (hFMap : paddedScan (aligned F 1 0) 0 0
      (exitCarry (aligned F 1 0).reverse 0) 8=C++[16])
    (hCState : Terminal16State (C++[16,16]) 0)
    (hCData : AlignedPaddedState C (D++[10]) 0 1 1 3 4 1) :
    PhaseEightZeroFourHeadData F C := by
  have hFNonempty : F≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hFMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_append,List.length_cons] at hLength
    have hCEmpty : C=[] := List.length_eq_zero.mp (by omega)
    have hClosed := hFMap
    rw [hEmpty,hCEmpty] at hClosed
    change ([8] : List Nat)=[16] at hClosed
    have hBad := congrArg (fun L : List Nat => L.headD 0) hClosed
    change (8 : Nat)=16 at hBad
    omega
  have hCNonempty : C≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hFMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_append,List.length_cons] at hLength
    exact hFNonempty (List.length_eq_zero.mp (by omega))
  obtain ⟨f,A,hFWord⟩ : ∃ f A, F=f::A := by
    cases F with
    | nil => exact False.elim (hFNonempty rfl)
    | cons f A => exact ⟨f,A,rfl⟩
  obtain ⟨c,B,hCWord⟩ : ∃ c B, C=c::B := by
    cases C with
    | nil => exact False.elim (hCNonempty rfl)
    | cons c B => exact ⟨c,B,rfl⟩
  have hA : bounded A := fun z hz =>
    hFData.source_bounded z (by rw [hFWord]; exact List.mem_cons_of_mem f hz)
  have hB : bounded B := fun z hz =>
    hCData.source_bounded z (by rw [hCWord]; exact List.mem_cons_of_mem c hz)
  let s := exitCarry A.reverse 0
  let r := exitCarry B.reverse 1
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hr : r≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hFSource : (f+s)/10=0 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry,s]
      using hFData.source_reverse
  have hCSource : (c+r)/10=1 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,r]
      using hCData.source_reverse
  have hFLower : 8≤f+1 := by
    have h := (terminal16_head_bounds (F++[10]) 8 hFState).1
    simpa only [hFWord,List.cons_append,List.headD_cons] using h
  have hCUpper : c≤10 := by
    have h := (terminal16_head_bounds (C++[16,16]) 0 hCState).2
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.zero_add] using h
  have hCHeads : c=9 ∨ c=10 := by omega
  let g := (f+1)%10+(f+s)%10
  let M := aligned A ((f+1)/10) 0
  have hGDef : g=(f+1)%10+(f+s)%10 := rfl
  have hForm : aligned F 1 0=g::M := by
    simp only [hFWord,aligned_cons,g,M,s]
  have hM : bounded M := fun z hz =>
    hFData.image_bounded z (by rw [hForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry M.reverse 0
  have hu : u≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hImageReverse : exitCarry (aligned F 1 0).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : g%10+(g+u)/10=c := by
    have h := congrArg (fun L : List Nat => L.headD 0) hFMap
    rw [hImageReverse,hForm] at h
    simpa only [padded_scan_cons,Nat.add_zero,hCWord,List.cons_append,
      List.headD_cons] using h
  have hCases :
      (f=8 ∧ c=9 ∧ s=1 ∧ g=18) ∨
      (f=9 ∧ c=9 ∧ s=0 ∧ g=9 ∧ u=0) ∨
      (f=9 ∧ c=10 ∧ s=0 ∧ g=9 ∧ u=1) := by omega
  rcases hCases with ⟨hF,hC,hS,hG⟩|⟨hF,hC,hS,hG,hU⟩|⟨hF,hC,hS,hG,hU⟩
  · have hFShape : F=8::A := by simpa only [hF] using hFWord
    have hCShape : C=9::B := by simpa only [hC] using hCWord
    have hASource : exitCarry A.reverse 0=1 := hS
    have hBSource : exitCarry B.reverse 1=1 := by change r=1; omega
    have hMShape : M=aligned A 0 0 := by
      simp only [M,hF,Nat.reduceAdd,Nat.reduceDiv]
    have hAImage : bounded (aligned A 0 0) := by simpa only [hMShape] using hM
    have hPad : (18+exitCarry M.reverse 0)%10=8+exitCarry M.reverse 0 := by
      change (18+u)%10=8+u
      omega
    have hTailM : paddedScan M 1 0 (8+exitCarry M.reverse 0) 8=B++[16] := by
      have h := congrArg List.tail hFMap
      simpa only [hForm,padded_scan_cons,hG,hCWord,hC,List.cons_append,
        List.tail_cons,Nat.add_zero,Nat.reduceDiv,hPad] using h
    have hTail : paddedScan (aligned A 0 0) 1 0
        (8+exitCarry (aligned A 0 0).reverse 0) 8=B++[16] := by
      simpa only [hMShape] using hTailM
    have hAData : AlignedPaddedState A (B++[16]) 0 0 0 9 8 1 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hASource
        source_reverse_bit := by decide
        scan := ⟨1,8+exitCarry (aligned A 0 0).reverse 0,
          by decide,by omega,hTail⟩ }
    have hANe : A≠[] := by
      intro hEmpty
      have hBad : (0 : Nat)=1 := by
        simpa only [hEmpty,List.reverse_nil,exitCarry] using hASource
      omega
    have hAState : Terminal16State (A++[10]) 0 :=
      terminal16_normal_step (A++[10]) 8 8
        (by simpa only [hFShape,List.cons_append] using hFState)
        (by decide) (by decide)
    have hBState : Terminal16State (B++[16,16]) 9 :=
      terminal16_normal_step (B++[16,16]) 0 9
        (by simpa only [hCShape,List.cons_append] using hCState)
        (by decide) (by decide)
    exact Or.inl ⟨A,B,hFShape,hCShape,hANe,hAState,hBState,hBSource,hAData,hTail⟩
  · have hFShape : F=9::A := by simpa only [hF] using hFWord
    have hCShape : C=9::B := by simpa only [hC] using hCWord
    have hASource : exitCarry A.reverse 0=0 := hS
    have hBSource : exitCarry B.reverse 1=1 := by change r=1; omega
    have hMShape : M=aligned A 1 0 := by
      simp only [M,hF,Nat.reduceAdd,Nat.reduceDiv]
    have hAImage : bounded (aligned A 1 0) := by simpa only [hMShape] using hM
    have hMReverse : exitCarry M.reverse 0=0 := hU
    have hAReverse : exitCarry (aligned A 1 0).reverse 0=0 := by
      simpa only [hMShape] using hMReverse
    have hTailM : paddedScan M 0 0 9 8=B++[16] := by
      have h := congrArg List.tail hFMap
      simpa only [hForm,padded_scan_cons,hG,hMReverse,hCWord,hC,List.cons_append,
        List.tail_cons,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod] using h
    have hTail : paddedScan (aligned A 1 0) 0 0 9 8=B++[16] := by
      simpa only [hMShape] using hTailM
    have hAData : AlignedPaddedState A (B++[16]) 1 0 0 9 8 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hASource
        source_reverse_bit := by decide
        scan := ⟨0,9,by decide,by omega,hTail⟩ }
    have hANe : A≠[] := by
      intro hEmpty
      have hLength := congrArg List.length hTail
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hLength
      simp only [hEmpty,List.length_nil,List.length_append,List.length_cons] at hLength
      have hBEmpty : B=[] := List.length_eq_zero.mp (by omega)
      have hClosed := hTail
      rw [hEmpty,hBEmpty] at hClosed
      change ([17] : List Nat)=[16] at hClosed
      have hBad := congrArg (fun L : List Nat => L.headD 0) hClosed
      change (17 : Nat)=16 at hBad
      omega
    have hAState : Terminal16State (A++[10]) 1 :=
      terminal16_normal_step (A++[10]) 8 9
        (by simpa only [hFShape,List.cons_append] using hFState)
        (by decide) (by decide)
    have hBState : Terminal16State (B++[16,16]) 9 :=
      terminal16_normal_step (B++[16,16]) 0 9
        (by simpa only [hCShape,List.cons_append] using hCState)
        (by decide) (by decide)
    exact Or.inr (Or.inl
      ⟨A,B,hFShape,hCShape,hANe,hAState,hBState,hBSource,hAData,hAReverse,hTail⟩)
  · have hFShape : F=9::A := by simpa only [hF] using hFWord
    have hCShape : C=10::B := by simpa only [hC] using hCWord
    have hASource : exitCarry A.reverse 0=0 := hS
    have hMShape : M=aligned A 1 0 := by
      simp only [M,hF,Nat.reduceAdd,Nat.reduceDiv]
    have hAImage : bounded (aligned A 1 0) := by simpa only [hMShape] using hM
    have hMReverse : exitCarry M.reverse 0=1 := hU
    have hAReverse : exitCarry (aligned A 1 0).reverse 0=1 := by
      simpa only [hMShape] using hMReverse
    have hTailM : paddedScan M 0 0 0 8=B++[16] := by
      have h := congrArg List.tail hFMap
      simpa only [hForm,padded_scan_cons,hG,hMReverse,hCWord,hC,List.cons_append,
        List.tail_cons,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hTail : paddedScan (aligned A 1 0) 0 0 0 8=B++[16] := by
      simpa only [hMShape] using hTailM
    have hANe : A≠[] := by
      intro hEmpty
      have hBad := hAReverse
      rw [hEmpty] at hBad
      change (0 : Nat)=1 at hBad
      omega
    have hAState : Terminal16State (A++[10]) 1 :=
      terminal16_normal_step (A++[10]) 8 9
        (by simpa only [hFShape,List.cons_append] using hFState)
        (by decide) (by decide)
    have hLiteral : Terminal16State ((10::B)++[16,16]) 0 := by
      simpa only [hCShape] using hCState
    exact Or.inr (Or.inr
      ⟨A,B,hFShape,hCShape,hANe,hAState,hLiteral,hA,hAImage,hASource,hAReverse,hTail⟩)

def PhaseSixZeroFourNextData (Y F : List Nat) : Prop :=
  (∃ A Z, F=8::A ∧ Y=13::9::Z ∧
    Terminal16State (Z++[10,13]) 5 ∧
    AlignedPaddedState Z A 1 1 0 0 2 1 ∧
    paddedScan (aligned Z 1 1) 0 0
      (exitCarry (aligned Z 1 1).reverse 0) 2=A) ∨
  (∃ A Z, F=9::A ∧ Y=13::10::Z ∧
    Terminal16State (Z++[10,13]) 6 ∧
    AlignedPaddedState Z A 1 1 0 1 2 0 ∧
    paddedScan (aligned Z 1 1) 0 0
      (1+exitCarry (aligned Z 1 1).reverse 0) 2=A) ∨
  (∃ A Z, F=8::A ∧ Y=18::9::Z ∧
    Terminal16State (Z++[10,13]) 0 ∧
    AlignedPaddedState Z A 1 1 0 0 2 0 ∧
    exitCarry (aligned Z 1 1).reverse 0=1 ∧
    paddedScan (aligned Z 1 1) 1 0 0 2=A)

theorem phase6_zero_four_target_heads_complete_cut
    (Y A : List Nat) (f : Nat) (hf : f=8 ∨ f=9) (hANe : A≠[])
    (hYState : Terminal16State (Y++[10,13]) 9)
    (hYData : AlignedPaddedState Y (10::f::A) 1 1 0 2 2 1)
    (hYMap : paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=10::f::A) :
    PhaseSixZeroFourNextData Y (f::A) := by
  obtain ⟨y,E,s,k,hYWord,hValues,hEState,hEData,hEMap⟩ :=
    phase6_terminal_nine_target_ten_complete_cut Y (f::A)
      (by intro h; cases h) hYState hYData hYMap
  have hENe : E≠[] := by
    intro hEmpty
    have hLength := congrArg List.length hEMap
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hEmpty,List.length_nil,List.length_cons] at hLength
    exact hANe (List.length_eq_zero.mp (by omega))
  obtain ⟨e,Z,g,M,t,hEWord,he,hZ,htDef,ht,hGDef,hEImage,hg,hM,hMForm⟩ :=
    aligned_first_cell E (aligned E 1 1) 1
      hEData.source_bounded hEData.image_bounded rfl hENe
  let u := exitCarry M.reverse 0
  have hu : u≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hESource : (e+t)/10=s := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry,←htDef]
      using hEData.source_reverse
  have hELower : y-9≤e+1 := by
    have h := (terminal16_head_bounds (E++[10,13]) (y-9) hEState).1
    simpa only [hEWord,List.cons_append,List.headD_cons] using h
  have hEUpper : e≤y-9+10 := by
    have h := (terminal16_head_bounds (E++[10,13]) (y-9) hEState).2
    simpa only [hEWord,List.cons_append,List.headD_cons] using h
  have hImageReverse : exitCarry (aligned E 1 1).reverse 0=(g+u)/10 := by
    simp only [hEImage,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+k)%10+(8-k+(g+u)/10)=f := by
    have h := congrArg (fun L : List Nat => L.headD 0) hEMap
    rw [hImageReverse,hEImage] at h
    simpa only [padded_scan_cons,List.headD_cons] using h
  have hCases :
      (y=13 ∧ f=8 ∧ e=9 ∧ t=1 ∧ g=0 ∧ k=0) ∨
      (y=13 ∧ f=9 ∧ e=10 ∧ t=0 ∧ g=1 ∧ k=0) ∨
      (y=13 ∧ f=9 ∧ e=14 ∧ t=1 ∧ g=10 ∧ k=0) ∨
      (y=18 ∧ f=8 ∧ e=9 ∧ t=0 ∧ g=9 ∧ u=1 ∧ k=1) := by
    rcases hValues with ⟨hY,hS,hK⟩|⟨hY,hS,hK⟩ <;>
      rcases hf with hEight|hNine <;> omega
  rcases hCases with ⟨hY,hF,hE,hT,hG,hK⟩|
      ⟨hY,hF,hE,hT,hG,hK⟩|⟨hY,hF,hE,hT,hG,hK⟩|
      ⟨hY,hF,hE,hT,hG,hU,hK⟩
  · have hYShape : Y=13::9::Z := by simp only [hYWord,hY,hEWord,hE]
    have hZSource : exitCarry Z.reverse 1=1 := htDef.symm.trans hT
    have hMShape : M=aligned Z 1 1 := by
      simpa only [hE,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hPad : (0+exitCarry M.reverse 0)%10=exitCarry M.reverse 0 := by
      change (0+u)%10=u
      omega
    have hTailM : paddedScan M 0 0 (exitCarry M.reverse 0) 2=A := by
      have h := congrArg List.tail hEMap
      simpa only [hEImage,padded_scan_cons,hG,hK,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hTail : paddedScan (aligned Z 1 1) 0 0
        (exitCarry (aligned Z 1 1).reverse 0) 2=A := by
      simpa only [hMShape] using hTailM
    have hZData : AlignedPaddedState Z A 1 1 0 0 2 1 :=
      { source_bounded := hZ
        image_bounded := by simpa only [hMShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hZSource
        source_reverse_bit := by decide
        scan := ⟨0,exitCarry (aligned Z 1 1).reverse 0,
          by decide,by omega,hTail⟩ }
    have hZState : Terminal16State (Z++[10,13]) 5 :=
      terminal16_normal_step (Z++[10,13]) 4 9
        (by simpa only [hY,hEWord,hE,List.cons_append] using hEState)
        (by decide) (by decide)
    exact Or.inl ⟨A,Z,by simpa only [hF],hYShape,hZState,hZData,hTail⟩
  · have hYShape : Y=13::10::Z := by simp only [hYWord,hY,hEWord,hE]
    have hZSource : exitCarry Z.reverse 1=0 := htDef.symm.trans hT
    have hMShape : M=aligned Z 1 1 := by
      simpa only [hE,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hPad : (1+exitCarry M.reverse 0)%10=1+exitCarry M.reverse 0 := by
      change (1+u)%10=1+u
      omega
    have hTailM : paddedScan M 0 0 (1+exitCarry M.reverse 0) 2=A := by
      have h := congrArg List.tail hEMap
      simpa only [hEImage,padded_scan_cons,hG,hK,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hPad] using h
    have hTail : paddedScan (aligned Z 1 1) 0 0
        (1+exitCarry (aligned Z 1 1).reverse 0) 2=A := by
      simpa only [hMShape] using hTailM
    have hZData : AlignedPaddedState Z A 1 1 0 1 2 0 :=
      { source_bounded := hZ
        image_bounded := by simpa only [hMShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hZSource
        source_reverse_bit := by decide
        scan := ⟨0,1+exitCarry (aligned Z 1 1).reverse 0,
          by decide,by omega,hTail⟩ }
    have hZState : Terminal16State (Z++[10,13]) 6 :=
      terminal16_normal_step (Z++[10,13]) 4 10
        (by simpa only [hY,hEWord,hE,List.cons_append] using hEState)
        (by decide) (by decide)
    exact Or.inr (Or.inl ⟨A,Z,by simpa only [hF],hYShape,hZState,hZData,hTail⟩)
  · have hZSource : exitCarry Z.reverse 1=1 := htDef.symm.trans hT
    have hLiteral : Terminal16State (14::(Z++[10,13])) 4 := by
      simpa only [hY,hEWord,hE,List.cons_append] using hEState
    have hFullBound : bounded (Z++[10,13]) := by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hZ z hz
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with hz|hz <;> omega
    have hFullReverse : exitCarry (Z++[10,13]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hZSource
    exact False.elim (terminal16_excess_reverse_impossible
      (Z++[10,13]) 4 hLiteral hFullBound hFullReverse)
  · have hYShape : Y=18::9::Z := by simp only [hYWord,hY,hEWord,hE]
    have hZSource : exitCarry Z.reverse 1=0 := htDef.symm.trans hT
    have hMShape : M=aligned Z 1 1 := by
      simpa only [hE,Nat.reduceAdd,Nat.reduceDiv] using hMForm
    have hMReverse : exitCarry M.reverse 0=1 := hU
    have hZImageReverse : exitCarry (aligned Z 1 1).reverse 0=1 := by
      simpa only [hMShape] using hMReverse
    have hTailM : paddedScan M 1 0 0 2=A := by
      have h := congrArg List.tail hEMap
      simpa only [hEImage,padded_scan_cons,hG,hK,hMReverse,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hTail : paddedScan (aligned Z 1 1) 1 0 0 2=A := by
      simpa only [hMShape] using hTailM
    have hZData : AlignedPaddedState Z A 1 1 0 0 2 0 :=
      { source_bounded := hZ
        image_bounded := by simpa only [hMShape] using hM
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hZSource
        source_reverse_bit := by decide
        scan := ⟨1,0,by decide,by omega,hTail⟩ }
    have hZState : Terminal16State (Z++[10,13]) 0 :=
      terminal16_normal_step (Z++[10,13]) 9 9
        (by simpa only [hY,hEWord,hE,List.cons_append] using hEState)
        (by decide) (by decide)
    exact Or.inr (Or.inr
      ⟨A,Z,by simpa only [hF],hYShape,hZState,hZData,hZImageReverse,hTail⟩)

theorem phase8_phase10_phase6_zero_four_complete_cut
    (F C D Y : List Nat)
    (hFState : Terminal16State (F++[10]) 8)
    (hFData : AlignedPaddedState F (C++[16]) 1 0 0 0 8 0)
    (hFMap : paddedScan (aligned F 1 0) 0 0
      (exitCarry (aligned F 1 0).reverse 0) 8=C++[16])
    (hCState : Terminal16State (C++[16,16]) 0)
    (hCData : AlignedPaddedState C (D++[10]) 0 1 1 3 4 1)
    (hCMap : paddedScan (aligned C 0 1) 0 1
      (3+exitCarry (aligned C 0 1).reverse 1) 4=D++[10])
    (hYState : Terminal16State (Y++[10,13]) 9)
    (hYData : AlignedPaddedState Y (10::F) 1 1 0 2 2 1)
    (hYMap : paddedScan (aligned Y 1 1) 0 0
      (2+exitCarry (aligned Y 1 1).reverse 0) 2=10::F) :
    Terminal16State (C++[16,16]) 0 ∧
      AlignedPaddedState C (D++[10]) 0 1 1 3 4 1 ∧
      paddedScan (aligned C 0 1) 0 1
        (3+exitCarry (aligned C 0 1).reverse 1) 4=D++[10] ∧
      PhaseEightZeroFourHeadData F C ∧ PhaseSixZeroFourNextData Y F := by
  have hHeads := phase8_phase10_zero_four_first_heads F C D
    hFState hFData hFMap hCState hCData
  have hNext : PhaseSixZeroFourNextData Y F := by
    rcases hHeads with ⟨A,B,hFWord,hCWord,hANe,hRest⟩|
        ⟨A,B,hFWord,hCWord,hANe,hRest⟩|⟨A,B,hFWord,hCWord,hANe,hRest⟩
    · have h := phase6_zero_four_target_heads_complete_cut Y A 8
        (Or.inl rfl) hANe hYState
        (by simpa only [hFWord] using hYData)
        (by simpa only [hFWord] using hYMap)
      simpa only [hFWord] using h
    · have h := phase6_zero_four_target_heads_complete_cut Y A 9
        (Or.inr rfl) hANe hYState
        (by simpa only [hFWord] using hYData)
        (by simpa only [hFWord] using hYMap)
      simpa only [hFWord] using h
    · have h := phase6_zero_four_target_heads_complete_cut Y A 9
        (Or.inr rfl) hANe hYState
        (by simpa only [hFWord] using hYData)
        (by simpa only [hFWord] using hYMap)
      simpa only [hFWord] using h
  exact ⟨hCState,hCData,hCMap,hHeads,hNext⟩

#print axioms phase8_phase10_zero_four_first_heads
#print axioms phase6_zero_four_target_heads_complete_cut
#print axioms phase8_phase10_phase6_zero_four_complete_cut
end B581Row107ZeroFourNextCut
end UniformCapLeftTailDynamics
