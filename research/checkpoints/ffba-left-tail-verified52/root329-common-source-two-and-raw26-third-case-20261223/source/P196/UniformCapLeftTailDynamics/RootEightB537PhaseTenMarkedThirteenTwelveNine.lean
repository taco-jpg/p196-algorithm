import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Use the original raw26 tenth target9 after the retained target12.
The source excess13/state3 is transferred only through exact following
coefficients2 or6, using the accepted low-cell supplier.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTenMarkedThirteenTwelveNine

def MarkedTwelveNineResidual (X R : List Nat) : Prop :=
  ∃ J, bounded J ∧
    ((X=2::6::J ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) ∧
      exitCarry J.reverse 1=1 ∧ Terminal16State (J++[16,16]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 0 1) 1 1
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned J 0 1).reverse 1) 4=R) ∨
     (X=6::12::J ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=0 ∧ Terminal16State (J++[16,16]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 0 1
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R) ∨
     (X=6::16::J ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) ∧
      exitCarry J.reverse 1=1 ∧ Terminal16State (J++[16,16]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned J 1 1) 1 1
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned J 1 1).reverse 1) 4=R))

theorem phase10_marked_thirteen_twelve_nine
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (13::(X++[16,16])) 3)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      12::9::R) : MarkedTwelveNineResidual X R := by
  have hStart : AlignedPaddedState X (12::9::R) 1 1 1 7 4 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (9::R) 1 1 1 7 4 0 5
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=2 ∧ s=0) ∨ (x=6 ∧ s=1) := by omega
  rcases hCases with ⟨hx2,hsZero⟩ | ⟨hx6,hsOne⟩
  · have hMarked : Terminal16State (13::2::(A++[16,16])) 3 := by
      simpa only [hShape,hx2,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 3 :=
      terminal16_excess_low_including_zero_step (A++[16,16]) 3 2
        (by decide) hMarked
    have hAState : AlignedPaddedState A (9::R) 0 1 1 5 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,J,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 0 1 1 5 4 0 4
        hAState hR (by decide) (by decide)
    have hSecond : (a=2 ∧ t=0) ∨ (a=6 ∧ t=1) := by omega
    rcases hSecond with ⟨ha2,htZero⟩ | ⟨ha6,htOne⟩
    · have hJr : exitCarry J.reverse 1=0 := by
        simpa only [htZero] using hAfter2.source_reverse
      have hDeficit : Terminal16State (2::(J++[16,16])) 3 := by
        simpa only [hShape2,ha2,List.cons_append] using hATerminal
      have hPaddedReverse : exitCarry (J++[16,16]).reverse 1=0 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,hJr,
          Nat.reduceAdd,Nat.reduceDiv]
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible (J++[16,16]) 3
          (by decide) hDeficit hPaddedReverse)
    · have hJr : exitCarry J.reverse 1=1 := by
        simpa only [htOne] using hAfter2.source_reverse
      have hSix : Terminal16State (6::(J++[16,16])) 3 := by
        simpa only [hShape2,ha6,List.cons_append] using hATerminal
      have hJTerminal : Terminal16State (J++[16,16]) 3 :=
        terminal16_normal_step (J++[16,16]) 3 6 hSix (by decide) (by decide)
      let G := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
      have hG : bounded G := hAfter2.image_bounded
      have hWord : X=2::6::J := by rw [hShape,hx2,hShape2,ha6]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1=5::13::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hJr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          12::9::paddedScan G 1 1 (3+exitCarry G.reverse 1) 4=12::9::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨J,hAfter2.source_bounded,Or.inl
        ⟨hWord,hG,hJr,hJTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hMarked : Terminal16State (13::6::(A++[16,16])) 3 := by
      simpa only [hShape,hx6,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 7 :=
      terminal16_excess_low_including_zero_step (A++[16,16]) 3 6
        (by decide) hMarked
    have hAState : AlignedPaddedState A (9::R) 0 1 1 5 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,J,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 0 1 1 5 4 1 4
        hAState hR (by decide) (by decide)
    have hSecond : (a=12 ∧ t=0) ∨ (a=16 ∧ t=1) := by omega
    rcases hSecond with ⟨ha12,htZero⟩ | ⟨ha16,htOne⟩
    · have hJr : exitCarry J.reverse 1=0 := by
        simpa only [htZero] using hAfter2.source_reverse
      have hTwelve : Terminal16State (12::(J++[16,16])) 7 := by
        simpa only [hShape2,ha12,List.cons_append] using hATerminal
      have hJTerminal : Terminal16State (J++[16,16]) 5 :=
        terminal16_normal_step (J++[16,16]) 7 12 hTwelve (by decide) (by decide)
      let G := N152CarrySeparation.NeutralRunInverse.aligned J 1 1
      have hG : bounded G := hAfter2.image_bounded
      have hWord : X=6::12::J := by rw [hShape,hx6,hShape2,ha12]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1=14::4::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hJr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          12::9::paddedScan G 0 1 (4+exitCarry G.reverse 1) 4=12::9::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨J,hAfter2.source_bounded,Or.inr (Or.inl
        ⟨hWord,hG,hJr,hJTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩)⟩
    · have hJr : exitCarry J.reverse 1=1 := by
        simpa only [htOne] using hAfter2.source_reverse
      have hSixteen : Terminal16State (16::(J++[16,16])) 7 := by
        simpa only [hShape2,ha16,List.cons_append] using hATerminal
      have hJTerminal : Terminal16State (J++[16,16]) 9 :=
        terminal16_normal_step (J++[16,16]) 7 16 hSixteen (by decide) (by decide)
      let G := N152CarrySeparation.NeutralRunInverse.aligned J 1 1
      have hG : bounded G := hAfter2.image_bounded
      have hWord : X=6::16::J := by rw [hShape,hx6,hShape2,ha16]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1=14::13::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hJr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      have hFull :
          12::9::paddedScan G 1 1 (3+exitCarry G.reverse 1) 4=12::9::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨J,hAfter2.source_bounded,Or.inr (Or.inr
        ⟨hWord,hG,hJr,hJTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩)⟩

#print axioms phase10_marked_thirteen_twelve_nine
end B537PhaseTenMarkedThirteenTwelveNine
end UniformCapLeftTailDynamics
