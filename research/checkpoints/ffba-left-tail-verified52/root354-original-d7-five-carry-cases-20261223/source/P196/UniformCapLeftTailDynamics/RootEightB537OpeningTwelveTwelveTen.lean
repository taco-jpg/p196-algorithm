import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The same opening map at output12,12,10 has four source forms.
The excess13/state3 form remains literal, and every complete remaining
map retains its actual outer inlet. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningTwelveTwelveTen

def OpeningTwelveTwelveTenCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    ((X=4::6::13::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State (13::(A++[10,13])) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=R) ∨
     (X=8::12::7::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State (A++[10,13]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=R) ∨
     (X=8::16::12::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=1 ∧ Terminal16State (A++[10,13]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=R) ∨
     (X=8::16::17::A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State (A++[10,13]) 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0) 2=R))

theorem opening_twelve_twelve_ten
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        12::12::10::R) : OpeningTwelveTwelveTenCases X R := by
  have hStart : AlignedPaddedState X (12::12::10::R) 0 1 0 4 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (12::10::R) 0 1 0 4 2 0 8 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=4 ∧ s=0) ∨ (x=8 ∧ s=1) := by omega
  rcases hCases with ⟨hx4,hsZero⟩ | ⟨hx8,hsOne⟩
  · have hFour : Terminal16State (4::(B++[10,13])) 1 := by
      simpa only [hShape,hx4,List.cons_append] using hTerminal
    have hBTerminal : Terminal16State (B++[10,13]) 3 :=
      terminal16_normal_step (B++[10,13]) 1 4 hFour (by decide) (by decide)
    have hBState : AlignedPaddedState B (12::10::R) 0 1 0 8 2 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B (10::R) 0 1 0 8 2 0 4 hBState
        (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (b=2 ∧ t=0) ∨ (b=6 ∧ t=1) := by omega
    rcases hCases2 with ⟨hb2,htZero⟩ | ⟨hb6,htOne⟩
    · have hDeficit : Terminal16State (2::(C++[10,13])) 3 := by
        simpa only [hShape2,hb2,List.cons_append] using hBTerminal
      have hCr : exitCarry C.reverse 1=0 := by
        simpa only [htZero] using hAfter2.source_reverse
      have hPadReverse : exitCarry (C++[10,13]).reverse 1=0 :=
        (terminal_ten_thirteen_reverse_one C).trans hCr
      exact False.elim (terminal16_deficit_reverse_zero_impossible
        (C++[10,13]) 3 (by decide) hDeficit hPadReverse)
    · have hSix : Terminal16State (6::(C++[10,13])) 3 := by
        simpa only [hShape2,hb6,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10,13]) 3 :=
        terminal16_normal_step (C++[10,13]) 3 6 hSix (by decide) (by decide)
      have hCState : AlignedPaddedState C (10::R) 0 1 0 4 2 1 := by
        simpa only [htOne] using hAfter2
      obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step C R 0 1 0 4 2 1 6 hCState hR
          (by decide) (by decide)
      have hUpper : c≤13 := by
        have hh := (terminal16_head_bounds (C++[10,13]) 3 hCTerminal).2
        simpa only [hShape3,List.cons_append,List.headD_cons] using hh
      have hc13 : c=13 := by omega
      have hvZero : v=0 := by omega
      have hAState : AlignedPaddedState A R 1 1 0 6 2 0 := by
        simpa only [hvZero] using hAfter3
      have hMarked : Terminal16State (13::(A++[10,13])) 3 := by
        simpa only [hShape3,hc13,List.cons_append] using hCTerminal
      have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
      have hWord : X=4::6::13::A := by rw [hShape,hx4,hShape2,hb6,hShape3,hc13]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 0 1=8::13::6::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          12::12::10::paddedScan G 0 0 (6+exitCarry G.reverse 0) 2=12::12::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 0 0 (6+exitCarry G.reverse 0) 2=R :=
        (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
      exact ⟨A,hAState.source_bounded,Or.inl ⟨hWord,hG,hAr,hMarked,hTail⟩⟩
  · have hEight : Terminal16State (8::(B++[10,13])) 1 := by
      simpa only [hShape,hx8,List.cons_append] using hTerminal
    have hBTerminal : Terminal16State (B++[10,13]) 7 :=
      terminal16_normal_step (B++[10,13]) 1 8 hEight (by decide) (by decide)
    have hBState : AlignedPaddedState B (12::10::R) 0 1 0 8 2 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B (10::R) 0 1 0 8 2 1 4 hBState
        (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (b=12 ∧ t=0) ∨ (b=16 ∧ t=1) := by omega
    rcases hCases2 with ⟨hb12,htZero⟩ | ⟨hb16,htOne⟩
    · have hTwelve : Terminal16State (12::(C++[10,13])) 7 := by
        simpa only [hShape2,hb12,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10,13]) 5 :=
        terminal16_normal_step (C++[10,13]) 7 12 hTwelve (by decide) (by decide)
      have hCState : AlignedPaddedState C (10::R) 1 1 0 4 2 0 := by
        simpa only [htZero] using hAfter2
      obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step C R 1 1 0 4 2 0 6 hCState hR
          (by decide) (by decide)
      have hLower : 5≤c+1 := by
        have hh := (terminal16_head_bounds (C++[10,13]) 5 hCTerminal).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hh
      have hc7 : c=7 := by omega
      have hvZero : v=0 := by omega
      have hAState : AlignedPaddedState A R 0 1 0 6 2 0 := by
        simpa only [hvZero] using hAfter3
      have hSeven : Terminal16State (7::(A++[10,13])) 5 := by
        simpa only [hShape3,hc7,List.cons_append] using hCTerminal
      have hATerminal : Terminal16State (A++[10,13]) 2 :=
        terminal16_normal_step (A++[10,13]) 5 7 hSeven (by decide) (by decide)
      have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
      have hWord : X=8::12::7::A := by rw [hShape,hx8,hShape2,hb12,hShape3,hc7]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 0 1=17::4::15::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          12::12::10::paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=12::12::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=R :=
        (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
      exact ⟨A,hAState.source_bounded,Or.inr (Or.inl
        ⟨hWord,hG,hAr,hATerminal,hTail⟩)⟩
    · have hSixteen : Terminal16State (16::(C++[10,13])) 7 := by
        simpa only [hShape2,hb16,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10,13]) 9 :=
        terminal16_normal_step (C++[10,13]) 7 16 hSixteen (by decide) (by decide)
      have hCState : AlignedPaddedState C (10::R) 1 1 0 4 2 1 := by
        simpa only [htOne] using hAfter2
      obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step C R 1 1 0 4 2 1 6 hCState hR
          (by decide) (by decide)
      have hCases3 : (c=12 ∧ v=1) ∨ (c=17 ∧ v=0) := by omega
      rcases hCases3 with ⟨hc12,hvOne⟩ | ⟨hc17,hvZero⟩
      · have hAState : AlignedPaddedState A R 1 1 0 6 2 1 := by
          simpa only [hvOne] using hAfter3
        have hLiteral : Terminal16State (12::(A++[10,13])) 9 := by
          simpa only [hShape3,hc12,List.cons_append] using hCTerminal
        have hATerminal : Terminal16State (A++[10,13]) 3 :=
          terminal16_normal_step (A++[10,13]) 9 12 hLiteral (by decide) (by decide)
        have hAr : exitCarry A.reverse 1=1 := hAState.source_reverse
        have hWord : X=8::16::12::A := by
          rw [hShape,hx8,hShape2,hb16,hShape3,hc12]
        let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
        have hG : bounded G := hAState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 0 1=17::13::6::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            12::12::10::paddedScan G 0 0 (6+exitCarry G.reverse 0) 2=
              12::12::10::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 0 0 (6+exitCarry G.reverse 0) 2=R :=
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
        exact ⟨A,hAState.source_bounded,Or.inr (Or.inr (Or.inl
          ⟨hWord,hG,hAr,hATerminal,hTail⟩))⟩
      · have hAState : AlignedPaddedState A R 1 1 0 6 2 0 := by
          simpa only [hvZero] using hAfter3
        have hLiteral : Terminal16State (17::(A++[10,13])) 9 := by
          simpa only [hShape3,hc17,List.cons_append] using hCTerminal
        have hATerminal : Terminal16State (A++[10,13]) 8 :=
          terminal16_normal_step (A++[10,13]) 9 17 hLiteral (by decide) (by decide)
        have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
        have hWord : X=8::16::17::A := by
          rw [hShape,hx8,hShape2,hb16,hShape3,hc17]
        let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
        have hG : bounded G := hAState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 0 1=17::13::15::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            12::12::10::paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=
              12::12::10::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=R :=
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
        exact ⟨A,hAState.source_bounded,Or.inr (Or.inr (Or.inr
          ⟨hWord,hG,hAr,hATerminal,hTail⟩))⟩

#print axioms opening_twelve_twelve_ten
end B537OpeningTwelveTwelveTen
end UniformCapLeftTailDynamics
