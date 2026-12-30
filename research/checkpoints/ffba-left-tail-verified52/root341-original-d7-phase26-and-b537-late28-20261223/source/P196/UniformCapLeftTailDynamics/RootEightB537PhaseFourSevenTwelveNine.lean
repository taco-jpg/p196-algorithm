import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourEightTenThree

/-! Continue the existing exact phase4 first-two-cell cut through targets7,12,9.
The source continuation6 is excluded by its same terminal9 lower bound.
All three surviving full maps retain their actual outer inlets.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537PhaseFourEightTenThree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseFourSevenTwelveNine

def SevenTwelveNineResidual (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    ((X=8::6::2::4::5::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State A 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=R) ∨
     (X=8::6::2::8::10::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=1 ∧ Terminal16State A 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R) ∨
     (X=8::6::2::8::15::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State A 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
        (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R))

theorem phase4_eight_ten_seven_twelve_nine
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State X 3)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
        8::10::7::12::9::R) : SevenTwelveNineResidual X R := by
  obtain ⟨D,hDWord,hD,hDImage,hDr,hDTerminal,hCut⟩ :=
    phase4_eight_ten_two X (7::12::9::R) (by intro he; cases he)
      hX hImage hReverse hTerminal hMap
  have hStart : AlignedPaddedState D (7::12::9::R) 0 1 1 3 4 0 :=
    { source_bounded := hD
      image_bounded := hDImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hDr
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1,
        by decide,by omega,hCut⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step D (12::9::R) 0 1 1 3 4 0 4
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=2 ∧ s=0) ∨ (x=6 ∧ s=1) := by omega
  rcases hCases with ⟨hx2,hsZero⟩ | ⟨hx6,hsOne⟩
  · have hTwo : Terminal16State (2::A) 1 := by
      simpa only [hShape,hx2] using hDTerminal
    have hATerminal : Terminal16State A 1 :=
      terminal16_normal_step A 1 2 hTwo (by decide) (by decide)
    have hAState : AlignedPaddedState A (12::9::R) 0 1 1 4 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,B,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (9::R) 0 1 1 4 4 0 8
        hAState (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (a=4 ∧ t=0) ∨ (a=8 ∧ t=1) := by omega
    rcases hCases2 with ⟨ha4,htZero⟩ | ⟨ha8,htOne⟩
    · have hFour : Terminal16State (4::B) 1 := by
        simpa only [hShape2,ha4] using hATerminal
      have hBTerminal : Terminal16State B 3 :=
        terminal16_normal_step B 1 4 hFour (by decide) (by decide)
      have hBState : AlignedPaddedState B (9::R) 0 1 1 8 4 0 := by
        simpa only [htZero] using hAfter2
      obtain ⟨b,C,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step B R 0 1 1 8 4 0 1
          hBState hR (by decide) (by decide)
      have hLower : 3≤b+1 := by
        have hb := (terminal16_head_bounds B 3 hBTerminal).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hb
      have hb5 : b=5 := by omega
      have huZero : u=0 := by omega
      have hCState : AlignedPaddedState C R 0 1 1 1 4 0 := by
        simpa only [huZero] using hAfter3
      have hFive : Terminal16State (5::C) 3 := by
        simpa only [hShape3,hb5] using hBTerminal
      have hCTerminal : Terminal16State C 2 :=
        terminal16_normal_step C 3 5 hFive (by decide) (by decide)
      have hCr : exitCarry C.reverse 1=0 := hCState.source_reverse
      have hWord : X=8::6::2::4::5::C := by
        rw [hDWord,hShape,hx2,hShape2,ha4,hShape3,hb5]
      let G := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
      have hG : bounded G := hCState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 0 1=
            16::12::4::8::10::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          8::10::7::12::9::paddedScan G 1 1 (exitCarry G.reverse 1) 4=
            8::10::7::12::9::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 1 1 (exitCarry G.reverse 1) 4=R :=
        (List.cons.inj (List.cons.inj (List.cons.inj
          (List.cons.inj (List.cons.inj hFull).2).2).2).2).2
      exact ⟨C,hCState.source_bounded,Or.inl
        ⟨hWord,hG,hCr,hCTerminal,hTail⟩⟩
    · have hEight : Terminal16State (8::B) 1 := by
        simpa only [hShape2,ha8] using hATerminal
      have hBTerminal : Terminal16State B 7 :=
        terminal16_normal_step B 1 8 hEight (by decide) (by decide)
      have hBState : AlignedPaddedState B (9::R) 0 1 1 8 4 1 := by
        simpa only [htOne] using hAfter2
      obtain ⟨b,C,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step B R 0 1 1 8 4 1 1
          hBState hR (by decide) (by decide)
      have hCases3 : (b=10 ∧ u=1) ∨ (b=15 ∧ u=0) := by omega
      rcases hCases3 with ⟨hb10,huOne⟩ | ⟨hb15,huZero⟩
      · have hCState : AlignedPaddedState C R 1 1 1 1 4 1 := by
          simpa only [huOne] using hAfter3
        have hTen : Terminal16State (10::C) 7 := by
          simpa only [hShape3,hb10] using hBTerminal
        have hCTerminal : Terminal16State C 3 :=
          terminal16_normal_step C 7 10 hTen (by decide) (by decide)
        have hCr : exitCarry C.reverse 1=1 := hCState.source_reverse
        have hWord : X=8::6::2::8::10::C := by
          rw [hDWord,hShape,hx2,hShape2,ha8,hShape3,hb10]
        let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
        have hG : bounded G := hCState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 0 1=
              16::12::4::17::1::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
        have hFull :
            8::10::7::12::9::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=
              8::10::7::12::9::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=R :=
          (List.cons.inj (List.cons.inj (List.cons.inj
            (List.cons.inj (List.cons.inj hFull).2).2).2).2).2
        exact ⟨C,hCState.source_bounded,Or.inr (Or.inl
          ⟨hWord,hG,hCr,hCTerminal,hTail⟩)⟩
      · have hCState : AlignedPaddedState C R 1 1 1 1 4 0 := by
          simpa only [huZero] using hAfter3
        have hFifteen : Terminal16State (15::C) 7 := by
          simpa only [hShape3,hb15] using hBTerminal
        have hCTerminal : Terminal16State C 8 :=
          terminal16_normal_step C 7 15 hFifteen (by decide) (by decide)
        have hCr : exitCarry C.reverse 1=0 := hCState.source_reverse
        have hWord : X=8::6::2::8::15::C := by
          rw [hDWord,hShape,hx2,hShape2,ha8,hShape3,hb15]
        let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
        have hG : bounded G := hCState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 0 1=
              16::12::4::17::10::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
        have hFull :
            8::10::7::12::9::paddedScan G 1 1 (exitCarry G.reverse 1) 4=
              8::10::7::12::9::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 1 1 (exitCarry G.reverse 1) 4=R :=
          (List.cons.inj (List.cons.inj (List.cons.inj
            (List.cons.inj (List.cons.inj hFull).2).2).2).2).2
        exact ⟨C,hCState.source_bounded,Or.inr (Or.inr
          ⟨hWord,hG,hCr,hCTerminal,hTail⟩)⟩
  · have hSix : Terminal16State (6::A) 1 := by
      simpa only [hShape,hx6] using hDTerminal
    have hATerminal : Terminal16State A 5 :=
      terminal16_normal_step A 1 6 hSix (by decide) (by decide)
    have hAState : AlignedPaddedState A (12::9::R) 0 1 1 4 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,B,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (9::R) 0 1 1 4 4 1 8
        hAState (by intro he; cases he) (by decide) (by decide)
    have hUpper : a≤15 := by
      have hb := (terminal16_head_bounds A 5 hATerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons] using hb
    have ha14 : a=14 := by omega
    have htZero : t=0 := by omega
    have hFourteen : Terminal16State (14::B) 5 := by
      simpa only [hShape2,ha14] using hATerminal
    have hBTerminal : Terminal16State B 9 :=
      terminal16_normal_step B 5 14 hFourteen (by decide) (by decide)
    have hBState : AlignedPaddedState B (9::R) 1 1 1 8 4 0 := by
      simpa only [htZero] using hAfter2
    obtain ⟨b,C,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step B R 1 1 1 8 4 0 1
        hBState hR (by decide) (by decide)
    have hLower : 9≤b+1 := by
      have hb := (terminal16_head_bounds B 9 hBTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hb
    omega

#print axioms phase4_eight_ten_seven_twelve_nine
end B537PhaseFourSevenTwelveNine
end UniformCapLeftTailDynamics
