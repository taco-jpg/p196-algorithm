import P196.UniformCapLeftTailDynamics.RootEightPhaseTwoTerminalTwoPositiveHeadCut

/-! The U9 pair8,10 is coupled to the SAME complete phase4/6/8 words.
All source and image inlets and the literal10/16 borders are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwoTerminalTwoPositiveHeadCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9EightTenCoupledCut


theorem phase4_small_terminal_positive_target_bounds
    (A Z : List Nat) (b p : Nat) (hb : b≤1) (hp : p≤5)
    (hState : Terminal16State A b)
    (hMap : AlignedPaddedState A (Z++[10]) 0 1 1 p 4 1)
    (hExact : paddedScan (aligned A 0 1) 0 1
      (p+exitCarry (aligned A 0 1).reverse 1) 4=Z++[10])
    (hZ : bounded Z) (hZReverse : exitCarry Z.reverse 1=1) :
    p+9≤Z.headD 0 ∧ Z.headD 0≤p+10 := by
  have hAne : A≠[] := by
    intro hn
    have hh := (terminal16_head_bounds A b hState).2
    rw [hn] at hh
    change 16≤b+10 at hh
    omega
  have hZne : Z≠[] := by
    intro hn
    have hh := congrArg List.length hExact
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.nil_append,List.length_cons,List.length_nil] at hh
    have hz : A.length=0 := by omega
    exact hAne (List.length_eq_zero.mp hz)
  obtain ⟨x,T,hAWord⟩ : ∃ x T, A=x::T := by
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  obtain ⟨z,V,hZWord⟩ : ∃ z V, Z=z::V := by
    cases Z with
    | nil => exact False.elim (hZne rfl)
    | cons z V => exact ⟨z,V,rfl⟩
  have hx : x≤11 := by
    have hh := (terminal16_head_bounds A b hState).2
    have hu : x≤b+10 := by
      simpa only [hAWord,List.cons_append,List.headD_cons] using hh
    omega
  have hT : bounded T := fun a ha => hMap.source_bounded a
    (by rw [hAWord]; exact List.mem_cons_of_mem x ha)
  have hV : bounded V := fun a ha => hZ a
    (by rw [hZWord]; exact List.mem_cons_of_mem z ha)
  let s := exitCarry T.reverse 1
  let r := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hr : r≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  have hTarget : (z+r)/10=1 := by
    simpa only [hZWord,List.reverse_cons,exit_append,exitCarry,r]
      using hZReverse
  let g := x%10+(x+s)%10
  let G := aligned T (x/10) 1
  have hForm : aligned A 0 1=g::G := by
    simp only [hAWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImage : exitCarry (aligned A 0 1).reverse 1=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : g%10+(p+(g+u)/10)=z := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hExact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,hZWord,List.cons_append,List.headD_cons] using hh
  have hBounds : p+9≤z ∧ z≤p+10 := by
    dsimp only [g] at *
    omega
  simpa only [hZWord,List.headD_cons] using hBounds


theorem phase6_twelve_thirteen_reverse_zero_impossible
    (Z F : List Nat)
    (hLo : 12≤Z.headD 0) (hHi : Z.headD 0≤13)
    (hMap : AlignedPaddedState Z F 1 1 0 6 2 1)
    (hExact : paddedScan (aligned Z 1 1) 0 0
      (6+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFReverse : exitCarry F.reverse 0=0) : False := by
  obtain ⟨z,V,hWord⟩ : ∃ z V, Z=z::V := by
    cases Z with
    | nil => change 12≤0 at hLo; omega
    | cons z V => exact ⟨z,V,rfl⟩
  have hzLo : 12≤z := by simpa only [hWord,List.headD_cons] using hLo
  have hzHi : z≤13 := by simpa only [hWord,List.headD_cons] using hHi
  have hV : bounded V := fun a ha => hMap.source_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem z ha)
  let s := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hLow : (z+1)/10=1 := by omega
  let g := (z+1)%10+(z+s)%10
  let G := aligned V 1 1
  have hForm : aligned Z 1 1=g::G := by
    simp only [hWord,aligned_cons,hLow,g,G,s]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImage : exitCarry (aligned Z 1 1).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hReverse :
      (g%10+(6+(g+u)/10)+
        exitCarry (paddedScan G (g/10) 0 ((g+u)%10) 2).reverse 0)/10=0 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 0) hExact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,u,hFReverse] using hh
  dsimp only [g] at *
  omega

theorem phase6_fourteen_fifteen_reverse_one_impossible
    (Z F : List Nat)
    (hLo : 14≤Z.headD 0) (hHi : Z.headD 0≤15)
    (hMap : AlignedPaddedState Z F 1 1 0 1 2 1)
    (hExact : paddedScan (aligned Z 1 1) 1 0
      (exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hF : bounded F) (hFReverse : exitCarry F.reverse 0=1) : False := by
  obtain ⟨z,V,hWord⟩ : ∃ z V, Z=z::V := by
    cases Z with
    | nil => change 14≤0 at hLo; omega
    | cons z V => exact ⟨z,V,rfl⟩
  have hzLo : 14≤z := by simpa only [hWord,List.headD_cons] using hLo
  have hzHi : z≤15 := by simpa only [hWord,List.headD_cons] using hHi
  have hV : bounded V := fun a ha => hMap.source_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem z ha)
  let s := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hLow : (z+1)/10=1 := by omega
  let g := (z+1)%10+(z+s)%10
  let G := aligned V 1 1
  have hForm : aligned Z 1 1=g::G := by
    simp only [hWord,aligned_cons,hLow,g,G,s]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImage : exitCarry (aligned Z 1 1).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  let f := (g+1)%10+(g+u)/10
  let T := paddedScan G ((g+1)/10) 0 ((g+u)%10) 2
  have hFWord : F=f::T := by
    have hh := hExact.symm
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [u,f,T] using hh
  have hT : bounded T := fun a ha => hF a
    (by rw [hFWord]; exact List.mem_cons_of_mem f ha)
  have hTBit : exitCarry T.reverse 0≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
  have hReverse : (f+exitCarry T.reverse 0)/10=1 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry] using hFReverse
  dsimp only [f,g] at *
  omega


theorem phase2_terminal_nine_reverse_zero_target_impossible
    (P A : List Nat)
    (hState : Terminal16State (P++[10]) 9)
    (hMap : AlignedPaddedState P (A++[16]) 1 0 0 3 8 0)
    (hExact : paddedScan (aligned P 1 0) 0 0
      (3+exitCarry (aligned P 1 0).reverse 0) 8=A++[16])
    (hAReverse : exitCarry A.reverse 1=0) : False := by
  have hTargetReverse : exitCarry (A++[16]).reverse 1=0 := by
    rw [List.reverse_append,exit_append]
    change exitCarry A.reverse 1=0
    exact hAReverse
  have hPne : P≠[] := by
    intro hn
    have hNil := hExact
    rw [hn] at hNil
    change ([11] : List Nat)=A++[16] at hNil
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 1) hNil
    rw [hTargetReverse] at hh
    change (1 : Nat)=0 at hh
    omega
  obtain ⟨x,T,hWord⟩ : ∃ x T, P=x::T := by
    cases P with
    | nil => exact False.elim (hPne rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  have hLower : 9≤x+1 := by
    have hh := (terminal16_head_bounds (P++[10]) 9 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hT : bounded T := fun z hz => hMap.source_bounded z
    (by rw [hWord]; exact List.mem_cons_of_mem x hz)
  let s := exitCarry T.reverse 0
  have hs : s≤1 := exit_bound T.reverse 0 (by decide)
    (fun z hz => hT z (List.mem_reverse.mp hz))
  have hSource : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  let g := (x+1)%10+(x+s)%10
  let G := aligned T ((x+1)/10) 0
  have hForm : aligned P 1 0=g::G := by
    simp only [hWord,aligned_cons,g,G,s]
  have hG : bounded G := fun z hz => hMap.image_bounded z
    (by rw [hForm]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImage : exitCarry (aligned P 1 0).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hReverse :
      (g%10+(3+(g+u)/10)+
        exitCarry (paddedScan G (g/10) 0 ((g+u)%10) 8).reverse 1)/10=0 := by
    have hh := congrArg (fun W : List Nat => exitCarry W.reverse 1) hExact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero,List.reverse_cons,exit_append,exitCarry,u,
      hTargetReverse] using hh
  dsimp only [g] at *
  omega


theorem phase2_u9_eight_ten_coupled_head_cases
    (H D Z F E : List Nat)
    (hHState : Terminal16State (H++[10]) 2)
    (hHMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 1)
    (hHExact : paddedScan (aligned H 1 0) 0 0
      (1+exitCarry (aligned H 1 0).reverse 0) 8=D++[16])
    (hDState : Terminal16State D 1)
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hDExact : paddedScan (aligned D 0 1) 1 1
      (8+exitCarry (aligned D 0 1).reverse 1) 4=Z++[10])
    (hZState : Terminal16State (Z++[10,13]) 9)
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hZExact : paddedScan (aligned Z 1 1) 1 0
      (8+exitCarry (aligned Z 1 1).reverse 0) 2=F)
    (hFState : Terminal16State (F++[10]) 9)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hFExact : paddedScan (aligned F 1 0) 0 0
      (3+exitCarry (aligned F 1 0).reverse 0) 8=5::(E++[16]))
    (hEState : Terminal16State (E++[16,16]) 2) :
    (H.headD 0=11 ∧ D.headD 0=5 ∧ Z.headD 0=10 ∧ F.headD 0=10) ∨
    (H.headD 0=12 ∧ D.headD 0=6 ∧ Z.headD 0=12 ∧ F.headD 0=15) := by
  obtain ⟨x,P,d,A,s,hHWord,hDWord,hx,hs,hdLo,hdHi,hHCell,hPMap,hPExact⟩ :=
    phase2_terminal_two_positive_head_cut H D hHState hHMap hHExact
  have hENe : E≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (E++[16,16]) 2 hEState).2
    rw [hn] at hh
    change 16≤12 at hh
    omega
  obtain ⟨f,K,r,kF,hFWord,hf,hr,hkF,hFCell,hKTail⟩ :=
    aligned_padded_normal_step F (E++[16]) 1 0 0 3 8 1 2
      hFMap (by simp) (by decide) (by decide)
  have hKNe : K≠[] := by
    intro hn
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hKTail.scan
    have hh := congrArg List.length hScan
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil,List.length_append,List.length_cons] at hh
    have hz : E.length=0 := by omega
    exact hENe (List.length_eq_zero.mp hz)
  have hFCases : (f=10 ∧ r=1) ∨ (f=15 ∧ r=0) := by omega
  rcases hFCases with ⟨hFVal,hRVal⟩ | ⟨hFVal,hRVal⟩
  · have hZTarget : AlignedPaddedState Z (10::K) 1 1 0 9 2 1 := by
      simpa only [hFWord,hFVal] using hZMap
    obtain ⟨z,V,rZ,kZ,hZWord,hz,hrZ,hkZ,hZCell,hVTail⟩ :=
      aligned_padded_normal_step Z K 1 1 0 9 2 1 1
        hZTarget hKNe (by decide) (by decide)
    have hZCases : (z=10 ∧ rZ=0) ∨ (z=14 ∧ rZ=1) := by omega
    rcases hZCases with ⟨hZVal,hRZ⟩ | ⟨hZVal,hRZ⟩
    · have hDTarget : AlignedPaddedState D (10::(V++[10])) 0 1 1 9 4 0 := by
        simpa only [hZWord,hZVal,List.cons_append] using hDMap
      obtain ⟨d0,A0,rD,kD,hDWord0,hd,hrD,hkD,hDCell,hATail⟩ :=
        aligned_padded_normal_step D (V++[10]) 0 1 1 9 4 0 1
          hDTarget (by simp) (by decide) (by decide)
      obtain ⟨hd0,hA0⟩ := List.cons.inj (hDWord.symm.trans hDWord0)
      subst d0
      subst A0
      have hDFive : d=5 := by omega
      have hXEleven : x=11 := by omega
      exact Or.inl ⟨
        by simpa only [hHWord,List.headD_cons] using hXEleven,
        by simpa only [hDWord,List.headD_cons] using hDFive,
        by simpa only [hZWord,List.headD_cons] using hZVal,
        by simpa only [hFWord,List.headD_cons] using hFVal⟩
    · have hDTarget : AlignedPaddedState D (14::(V++[10])) 0 1 1 9 4 0 := by
        simpa only [hZWord,hZVal,List.cons_append] using hDMap
      obtain ⟨d0,A0,rD,kD,hDWord0,hd,hrD,hkD,hDCell,hATail⟩ :=
        aligned_padded_normal_step D (V++[10]) 0 1 1 9 4 0 5
          hDTarget (by simp) (by decide) (by decide)
      obtain ⟨hd0,hA0⟩ := List.cons.inj (hDWord.symm.trans hDWord0)
      subst d0
      subst A0
      have hValues : d=2 ∧ rD=1 := by omega
      obtain ⟨hDVal,hRD⟩ := hValues
      have hAState : Terminal16State A 1 :=
        terminal16_normal_step A 1 2
          (by simpa only [hDWord,hDVal] using hDState) (by decide) (by decide)
      have hAMap : AlignedPaddedState A (V++[10]) 0 1 1 5 4 1 := by
        simpa only [hRD] using hATail
      have hDForm : aligned D 0 1=5::aligned A 0 1 := by
        simp only [hDWord,hDVal,aligned_cons,hAMap.source_reverse,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hAImageBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
        exit_bound (aligned A 0 1).reverse 1 (by decide)
          (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
      have hAPad : (5+exitCarry (aligned A 0 1).reverse 1)%10=
          5+exitCarry (aligned A 0 1).reverse 1 := by omega
      have hAExact : paddedScan (aligned A 0 1) 0 1
          (5+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] := by
        have hh := congrArg List.tail hDExact
        simpa only [hDForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
          Nat.reduceDiv,hAPad,hZWord,List.cons_append] using hh
      have hVMap : AlignedPaddedState V K 1 1 0 1 2 1 := by
        simpa only [hRZ] using hVTail
      have hVBounds := phase4_small_terminal_positive_target_bounds A V 1 5
        (by decide) (by decide) hAState hAMap hAExact
        hVMap.source_bounded hVMap.source_reverse
      have hZForm : aligned Z 1 1=10::aligned V 1 1 := by
        simp only [hZWord,hZVal,aligned_cons,hVMap.source_reverse,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hVImageBit : exitCarry (aligned V 1 1).reverse 0≤1 :=
        exit_bound (aligned V 1 1).reverse 0 (by decide)
          (fun a ha => hVMap.image_bounded a (List.mem_reverse.mp ha))
      have hVPad : (10+exitCarry (aligned V 1 1).reverse 0)%10=
          exitCarry (aligned V 1 1).reverse 0 := by omega
      have hVExact : paddedScan (aligned V 1 1) 1 0
          (exitCarry (aligned V 1 1).reverse 0) 2=K := by
        have hh := congrArg List.tail hZExact
        simpa only [hZForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
          Nat.reduceDiv,hVPad,hFWord] using hh
      have hKReverse : exitCarry K.reverse 0=1 :=
        hKTail.source_reverse.trans hRVal
      exact False.elim (phase6_fourteen_fifteen_reverse_one_impossible V K
        (by simpa only [Nat.reduceAdd] using hVBounds.1)
        (by simpa only [Nat.reduceAdd] using hVBounds.2)
        hVMap hVExact hKTail.source_bounded hKReverse)

  · have hZTarget : AlignedPaddedState Z (15::K) 1 1 0 9 2 1 := by
      simpa only [hFWord,hFVal] using hZMap
    obtain ⟨z,V,rZ,kZ,hZWord,hz,hrZ,hkZ,hZCell,hVTail⟩ :=
      aligned_padded_normal_step Z K 1 1 0 9 2 1 6
        hZTarget hKNe (by decide) (by decide)
    have hZCases : (z=12 ∧ rZ=1) ∨ (z=17 ∧ rZ=0) := by omega
    rcases hZCases with ⟨hZVal,hRZ⟩ | ⟨hZVal,hRZ⟩
    · have hDTarget : AlignedPaddedState D (12::(V++[10])) 0 1 1 9 4 0 := by
        simpa only [hZWord,hZVal,List.cons_append] using hDMap
      obtain ⟨d0,A0,rD,kD,hDWord0,hd,hrD,hkD,hDCell,hATail⟩ :=
        aligned_padded_normal_step D (V++[10]) 0 1 1 9 4 0 3
          hDTarget (by simp) (by decide) (by decide)
      obtain ⟨hd0,hA0⟩ := List.cons.inj (hDWord.symm.trans hDWord0)
      subst d0
      subst A0
      have hDCases : (d=1 ∧ rD=1) ∨ (d=6 ∧ rD=0) := by omega
      rcases hDCases with ⟨hDVal,hRD⟩ | ⟨hDVal,hRD⟩
      · have hAState : Terminal16State A 0 :=
          terminal16_normal_step A 1 1
            (by simpa only [hDWord,hDVal] using hDState) (by decide) (by decide)
        have hAMap : AlignedPaddedState A (V++[10]) 0 1 1 3 4 1 := by
          simpa only [hRD] using hATail
        have hDForm : aligned D 0 1=3::aligned A 0 1 := by
          simp only [hDWord,hDVal,aligned_cons,hAMap.source_reverse,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hAImageBit : exitCarry (aligned A 0 1).reverse 1≤1 :=
          exit_bound (aligned A 0 1).reverse 1 (by decide)
            (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
        have hAPad : (3+exitCarry (aligned A 0 1).reverse 1)%10=
            3+exitCarry (aligned A 0 1).reverse 1 := by omega
        have hAExact : paddedScan (aligned A 0 1) 0 1
            (3+exitCarry (aligned A 0 1).reverse 1) 4=V++[10] := by
          have hh := congrArg List.tail hDExact
          simpa only [hDForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
            Nat.reduceDiv,hAPad,hZWord,List.cons_append] using hh
        have hVMap : AlignedPaddedState V K 1 1 0 6 2 1 := by
          simpa only [hRZ] using hVTail
        have hVBounds := phase4_small_terminal_positive_target_bounds A V 0 3
          (by decide) (by decide) hAState hAMap hAExact
          hVMap.source_bounded hVMap.source_reverse
        have hZForm : aligned Z 1 1=6::aligned V 1 1 := by
          simp only [hZWord,hZVal,aligned_cons,hVMap.source_reverse,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hVImageBit : exitCarry (aligned V 1 1).reverse 0≤1 :=
          exit_bound (aligned V 1 1).reverse 0 (by decide)
            (fun a ha => hVMap.image_bounded a (List.mem_reverse.mp ha))
        have hVPad : (6+exitCarry (aligned V 1 1).reverse 0)%10=
            6+exitCarry (aligned V 1 1).reverse 0 := by omega
        have hVExact : paddedScan (aligned V 1 1) 0 0
            (6+exitCarry (aligned V 1 1).reverse 0) 2=K := by
          have hh := congrArg List.tail hZExact
          simpa only [hZForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
            Nat.reduceDiv,hVPad,hFWord] using hh
        have hKReverse : exitCarry K.reverse 0=0 :=
          hKTail.source_reverse.trans hRVal
        exact False.elim (phase6_twelve_thirteen_reverse_zero_impossible V K
          (by simpa only [Nat.reduceAdd] using hVBounds.1)
          (by simpa only [Nat.reduceAdd] using hVBounds.2)
          hVMap hVExact hKReverse)
      · have hX : x=12 := by omega
        exact Or.inr ⟨
          by simpa only [hHWord,List.headD_cons] using hX,
          by simpa only [hDWord,List.headD_cons] using hDVal,
          by simpa only [hZWord,List.headD_cons] using hZVal,
          by simpa only [hFWord,List.headD_cons] using hFVal⟩
    · have hDTarget : AlignedPaddedState D (17::(V++[10])) 0 1 1 9 4 0 := by
        simpa only [hZWord,hZVal,List.cons_append] using hDMap
      obtain ⟨d0,A0,rD,kD,hDWord0,hd,hrD,hkD,hDCell,hATail⟩ :=
        aligned_padded_normal_step D (V++[10]) 0 1 1 9 4 0 8
          hDTarget (by simp) (by decide) (by decide)
      obtain ⟨hd0,hA0⟩ := List.cons.inj (hDWord.symm.trans hDWord0)
      subst d0
      subst A0
      have hValues : d=4 ∧ rD=0 ∧ x=11 ∧ s=0 := by omega
      obtain ⟨hDVal,hRD,hX,hS⟩ := hValues
      have hPState : Terminal16State (P++[10]) 9 :=
        terminal16_normal_step (P++[10]) 2 11
          (by simpa only [hHWord,hX,List.cons_append] using hHState)
          (by decide) (by decide)
      have hPFrame : AlignedPaddedState P (A++[16]) 1 0 0 3 8 0 := by
        simpa only [hDVal,hS,Nat.reduceSub] using hPMap
      have hPScan : paddedScan (aligned P 1 0) 0 0
          (3+exitCarry (aligned P 1 0).reverse 0) 8=A++[16] := by
        simpa only [hDVal,Nat.reduceSub] using hPExact
      have hAReverse : exitCarry A.reverse 1=0 :=
        hATail.source_reverse.trans hRD
      exact False.elim (phase2_terminal_nine_reverse_zero_target_impossible P A
        hPState hPFrame hPScan hAReverse)

#print axioms phase4_small_terminal_positive_target_bounds
#print axioms phase6_twelve_thirteen_reverse_zero_impossible
#print axioms phase6_fourteen_fifteen_reverse_one_impossible
#print axioms phase2_terminal_nine_reverse_zero_target_impossible
#print axioms phase2_u9_eight_ten_coupled_head_cases
end B581PhaseTwoU9EightTenCoupledCut
end UniformCapLeftTailDynamics
