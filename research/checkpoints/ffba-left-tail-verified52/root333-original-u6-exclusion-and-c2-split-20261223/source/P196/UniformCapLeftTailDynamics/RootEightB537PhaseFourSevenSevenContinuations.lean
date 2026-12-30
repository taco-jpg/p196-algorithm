import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourSevenTwelveNine

/-! Exact phase4 continuations through the two target7 cells.
The deficit0/state1 and excess15/state5 are retained literally.
The terminal8/source-zero alternative is excluded by the accepted
deficit reverse-zero theorem. SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B537PhaseFourSevenSevenContinuations

def ZeroTwoSevenSevenCases (U R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    ((U=3::0::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
      exitCarry A.reverse 1=1 ∧ Terminal16State (0::A) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=R) ∨
     (U=3::5::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State A 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=R) ∨
     (U=7::10::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=1 ∧ Terminal16State A 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R) ∨
     (U=7::15::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State (15::A) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R))

theorem phase4_zero_terminal_two_seven_seven
    (U R : List Nat) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 0 1))
    (hReverse : exitCarry U.reverse 1=0)
    (hTerminal : Terminal16State U 2)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) 1 1
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 0 1).reverse 1) 4=
        7::7::R) : ZeroTwoSevenSevenCases U R := by
  have hStart : AlignedPaddedState U (7::7::R) 0 1 1 1 4 0 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step U (7::R) 0 1 1 1 4 0 6
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=0) ∨ (x=7 ∧ s=1) := by omega
  rcases hCases with ⟨hx3,hsZero⟩ | ⟨hx7,hsOne⟩
  · have hFirst : Terminal16State (3::B) 2 := by
      simpa only [hShape,hx3] using hTerminal
    have hBTerminal : Terminal16State B 1 :=
      terminal16_normal_step B 2 3 hFirst (by decide) (by decide)
    have hBState : AlignedPaddedState B (7::R) 0 1 1 6 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,A,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B R 0 1 1 6 4 0 1
        hBState hR (by decide) (by decide)
    have hCases2 : (a=0 ∧ t=1) ∨
        (a=5 ∧ t=0) := by omega
    rcases hCases2 with ⟨haZero,htOne⟩ |
      ⟨ha5,htZero⟩
    · have hAState : AlignedPaddedState A R 0 1 1 1 4 1 := by
        simpa only [htOne] using hAfter2
      have hLiteral : Terminal16State (0::A) 1 := by
        simpa only [hShape2,haZero] using hBTerminal
      have hATerminal : Terminal16State (0::A) 1 := hLiteral
      have hAr : exitCarry A.reverse 1=1 := hAState.source_reverse
      have hWord : U=3::0::A := by rw [hShape,hx3,hShape2,haZero]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned U 0 1=6::1::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          7::7::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=7::7::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact ⟨A,hAState.source_bounded,Or.inl ⟨hWord,hG,hAr,hATerminal,hTail⟩⟩
    · have hAState : AlignedPaddedState A R 0 1 1 1 4 0 := by
        simpa only [htZero] using hAfter2
      have hLiteral : Terminal16State (5::A) 1 := by
        simpa only [hShape2,ha5] using hBTerminal
      have hATerminal : Terminal16State A 4 :=
        terminal16_normal_step A 1 5 hLiteral (by decide) (by decide)
      have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
      have hWord : U=3::5::A := by rw [hShape,hx3,hShape2,ha5]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned U 0 1=6::10::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          7::7::paddedScan G 1 1 (exitCarry G.reverse 1) 4=7::7::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 1 1 (exitCarry G.reverse 1) 4=R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact ⟨A,hAState.source_bounded,Or.inr (Or.inl ⟨hWord,hG,hAr,hATerminal,hTail⟩)⟩
  · have hFirst : Terminal16State (7::B) 2 := by
      simpa only [hShape,hx7] using hTerminal
    have hBTerminal : Terminal16State B 5 :=
      terminal16_normal_step B 2 7 hFirst (by decide) (by decide)
    have hBState : AlignedPaddedState B (7::R) 0 1 1 6 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,A,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B R 0 1 1 6 4 1 1
        hBState hR (by decide) (by decide)
    have hCases2 : (a=10 ∧ t=1) ∨
        (a=15 ∧ t=0) := by omega
    rcases hCases2 with ⟨ha10,htOne⟩ |
      ⟨ha15,htZero⟩
    · have hAState : AlignedPaddedState A R 1 1 1 1 4 1 := by
        simpa only [htOne] using hAfter2
      have hLiteral : Terminal16State (10::A) 5 := by
        simpa only [hShape2,ha10] using hBTerminal
      have hATerminal : Terminal16State A 5 :=
        terminal16_normal_step A 5 10 hLiteral (by decide) (by decide)
      have hAr : exitCarry A.reverse 1=1 := hAState.source_reverse
      have hWord : U=7::10::A := by rw [hShape,hx7,hShape2,ha10]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned U 0 1=15::1::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          7::7::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=7::7::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact ⟨A,hAState.source_bounded,Or.inr (Or.inr (Or.inl ⟨hWord,hG,hAr,hATerminal,hTail⟩))⟩
    · have hAState : AlignedPaddedState A R 1 1 1 1 4 0 := by
        simpa only [htZero] using hAfter2
      have hLiteral : Terminal16State (15::A) 5 := by
        simpa only [hShape2,ha15] using hBTerminal
      have hATerminal : Terminal16State (15::A) 5 := hLiteral
      have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
      have hWord : U=7::15::A := by rw [hShape,hx7,hShape2,ha15]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned U 0 1=15::10::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          7::7::paddedScan G 1 1 (exitCarry G.reverse 1) 4=7::7::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 1 1 (exitCarry G.reverse 1) 4=R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact ⟨A,hAState.source_bounded,Or.inr (Or.inr (Or.inr ⟨hWord,hG,hAr,hATerminal,hTail⟩))⟩

def PositiveThreeSevenSevenCases (U R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    ((U=12::10::A ∧ exitCarry A.reverse 1=0 ∧ Terminal16State A 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R) ∨
     (U=12::14::A ∧ exitCarry A.reverse 1=1 ∧ Terminal16State A 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R))

theorem phase4_positive_terminal_three_seven_seven
    (U R : List Nat) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1))
    (hReverse : exitCarry U.reverse 1=1)
    (hTerminal : Terminal16State U 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 0 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1) 4=
        7::7::R) : PositiveThreeSevenSevenCases U R := by
  have hStart : AlignedPaddedState U (7::7::R) 1 1 1 1 4 1 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step U (7::R) 1 1 1 1 4 1 6
      hStart (by intro he; cases he) (by decide) (by decide)
  have hUpper : x≤13 := by
    have hb := (terminal16_head_bounds U 3 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons] using hb
  have hx12 : x=12 := by omega
  have hsOne : s=1 := by omega
  have hTwelve : Terminal16State (12::B) 3 := by
    simpa only [hShape,hx12] using hTerminal
  have hBTerminal : Terminal16State B 9 :=
    terminal16_normal_step B 3 12 hTwelve (by decide) (by decide)
  have hBState : AlignedPaddedState B (7::R) 1 1 1 6 4 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,A,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step B R 1 1 1 6 4 1 1
      hBState hR (by decide) (by decide)
  have hCases : (a=10 ∧ t=0) ∨ (a=14 ∧ t=1) := by omega
  rcases hCases with ⟨ha10,htZero⟩ | ⟨ha14,htOne⟩
  · have hAState : AlignedPaddedState A R 1 1 1 1 4 0 := by
      simpa only [htZero] using hAfter2
    have hLiteral : Terminal16State (10::A) 9 := by
      simpa only [hShape2,ha10] using hBTerminal
    have hATerminal : Terminal16State A 1 :=
      terminal16_normal_step A 9 10 hLiteral (by decide) (by decide)
    have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
    have hWord : U=12::10::A := by rw [hShape,hx12,hShape2,ha10]
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned U 1 1=6::1::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull :
        7::7::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=7::7::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hTail : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=R :=
      (List.cons.inj (List.cons.inj hFull).2).2
    exact ⟨A,hAState.source_bounded,hG,Or.inl
      ⟨hWord,hAr,hATerminal,hTail⟩⟩
  · have hAState : AlignedPaddedState A R 1 1 1 1 4 1 := by
      simpa only [htOne] using hAfter2
    have hLiteral : Terminal16State (14::A) 9 := by
      simpa only [hShape2,ha14] using hBTerminal
    have hATerminal : Terminal16State A 5 :=
      terminal16_normal_step A 9 14 hLiteral (by decide) (by decide)
    have hAr : exitCarry A.reverse 1=1 := hAState.source_reverse
    have hWord : U=12::14::A := by rw [hShape,hx12,hShape2,ha14]
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned U 1 1=6::10::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull :
        7::7::paddedScan G 1 1 (exitCarry G.reverse 1) 4=7::7::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hTail : paddedScan G 1 1 (exitCarry G.reverse 1) 4=R :=
      (List.cons.inj (List.cons.inj hFull).2).2
    exact ⟨A,hAState.source_bounded,hG,Or.inr
      ⟨hWord,hAr,hATerminal,hTail⟩⟩

theorem phase4_zero_terminal_eight_seven_impossible
    (U R : List Nat) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1))
    (hReverse : exitCarry U.reverse 1=0)
    (hTerminal : Terminal16State U 8)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 1 1
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1) 4=
        7::R) : False := by
  have hStart : AlignedPaddedState U (7::R) 1 1 1 1 4 0 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step U R 1 1 1 1 4 0 6
      hStart hR (by decide) (by decide)
  have hLower : 8≤x+1 := by
    have hb := (terminal16_head_bounds U 8 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hb
  have hx7 : x=7 := by omega
  have hsZero : s=0 := by omega
  have hLiteral : Terminal16State (7::A) 8 := by
    simpa only [hShape,hx7] using hTerminal
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hsZero] using hAfter.source_reverse
  exact terminal16_deficit_reverse_zero_impossible A 8 (by decide) hLiteral hAr

#print axioms phase4_zero_terminal_two_seven_seven
#print axioms phase4_positive_terminal_three_seven_seven
#print axioms phase4_zero_terminal_eight_seven_impossible
end B537PhaseFourSevenSevenContinuations
end UniformCapLeftTailDynamics
