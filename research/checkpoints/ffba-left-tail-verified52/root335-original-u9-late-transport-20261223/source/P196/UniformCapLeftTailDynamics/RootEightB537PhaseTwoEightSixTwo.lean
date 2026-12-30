import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoEarlierTailExclusions
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoTenTwelveEightFive

/-! Exact phase2 source refinement for the raw26 earlier target8,6,2
and its two allowed following pairs4,5 or8,10. Every literal10 boundary,
outer inlet and reverse0 port is retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537PhaseTwoEarlierTailExclusions B537PhaseTwoTenTwelveEightFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoEightSixTwo

def ZeroFiveEightSixTwoCase (U R : List Nat) : Prop :=
  ∃ A, U=6::10::10::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
    exitCarry A 1=0 ∧ exitCarry A.reverse 0=0 ∧
    Terminal16State (A++[10]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R

def PositiveNineEightSixTwoCases (U R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
    exitCarry A 1=0 ∧
    ((U=12::4::10::A ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R) ∨
     (U=16::14::10::A ∧ exitCarry A.reverse 0=0 ∧
      Terminal16State (A++[10]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R) ∨
     (U=16::14::14::A ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 7 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 1 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R))

theorem phase2_zero_five_eight_six_two
    (U R : List Nat) (d e : Nat)
    (hPair : (d=4 ∧ e=5) ∨ (d=8 ∧ e=10)) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 0))
    (hForward : exitCarry U 1=0)
    (hReverse : exitCarry U.reverse 0=0)
    (hTerminal : Terminal16State (U++[10]) 5)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 0) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0) 8=
        8::6::2::d::e::R) : ZeroFiveEightSixTwoCase U (d::e::R) := by
  have hStart : AlignedPaddedState U (8::6::2::d::e::R) 1 0 0 3 8 0 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step U (6::2::d::e::R) 1 0 0 3 8 0 5
      hStart (by intro he; cases he) (by decide) (by decide)
  have hLower : 5≤x+1 := by
    have hb := (terminal16_head_bounds (U++[10]) 5 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hb
  have hx6 : x=6 := by omega
  have hsOne : s=1 := by omega
  have hSix : Terminal16State (6::(B++[10])) 5 := by
    simpa only [hShape,hx6,List.cons_append] using hTerminal
  have hBTerminal : Terminal16State (B++[10]) 1 :=
    terminal16_normal_step (B++[10]) 5 6 hSix (by decide) (by decide)
  have hBState : AlignedPaddedState B (6::2::d::e::R) 0 0 0 5 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step B (2::d::e::R) 0 0 0 5 8 1 1
      hBState (by intro he; cases he) (by decide) (by decide)
  have hUpper : b≤11 := by
    have hb := (terminal16_head_bounds (B++[10]) 1 hBTerminal).2
    simpa only [hShape2,List.cons_append,List.headD_cons] using hb
  have hb10 : b=10 := by omega
  have htOne : t=1 := by omega
  have hTen : Terminal16State (10::(C++[10])) 1 := by
    simpa only [hShape2,hb10,List.cons_append] using hBTerminal
  have hCTerminal : Terminal16State (C++[10]) 9 :=
    terminal16_normal_step (C++[10]) 1 10 hTen (by decide) (by decide)
  have hCState : AlignedPaddedState C (2::d::e::R) 1 0 0 1 8 1 := by
    simpa only [htOne] using hAfter2
  obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
    aligned_padded_normal_step C (d::e::R) 1 0 0 1 8 1 1
      hCState (by intro he; cases he) (by decide) (by decide)
  have hCases : (c=10 ∧ v=0) ∨ (c=14 ∧ v=1) := by omega
  rcases hCases with ⟨hc10,hvZero⟩ | ⟨hc14,hvOne⟩
  · have hAState : AlignedPaddedState A (d::e::R) 1 0 0 1 8 0 := by
      simpa only [hvZero] using hAfter3
    have hLiteral : Terminal16State (10::(A++[10])) 9 := by
      simpa only [hShape3,hc10,List.cons_append] using hCTerminal
    have hATerminal : Terminal16State (A++[10]) 1 :=
      terminal16_normal_step (A++[10]) 9 10 hLiteral (by decide) (by decide)
    have hAr : exitCarry A.reverse 0=0 := hAState.source_reverse
    have hWord : U=6::10::10::A := by
      rw [hShape,hx6,hShape2,hb10,hShape3,hc10]
    have hAForward : exitCarry A 1=0 := by
      simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned U 1 0=14::1::1::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        8::6::2::paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hTail : paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=d::e::R :=
      (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
    exact ⟨A,hWord,hAState.source_bounded,hG,hAForward,hAr,hATerminal,hTail⟩
  · have hAState : AlignedPaddedState A (d::e::R) 1 0 0 1 8 1 := by
      simpa only [hvOne] using hAfter3
    have hLiteral : Terminal16State (14::(A++[10])) 9 := by
      simpa only [hShape3,hc14,List.cons_append] using hCTerminal
    have hATerminal : Terminal16State (A++[10]) 5 :=
      terminal16_normal_step (A++[10]) 9 14 hLiteral (by decide) (by decide)
    have hAr : exitCarry A.reverse 0=1 := hAState.source_reverse
    have hWord : U=6::10::14::A := by
      rw [hShape,hx6,hShape2,hb10,hShape3,hc14]
    have hAForward : exitCarry A 1=0 := by
      simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned U 1 0=14::1::10::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        8::6::2::paddedScan G 1 0 (exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 8=d::e::R :=
      (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
    exact False.elim (phase2_terminal_five_four_five_or_eight_ten_impossible
      A R d e hPair hR hAState.source_bounded hG hAr hATerminal hTail)

theorem phase2_positive_nine_eight_six_two
    (U R : List Nat) (d e : Nat)
    (hPair : (d=4 ∧ e=5) ∨ (d=8 ∧ e=10)) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 0))
    (hForward : exitCarry U 1=0)
    (hReverse : exitCarry U.reverse 0=1)
    (hTerminal : Terminal16State (U++[10]) 9)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 0) 1 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0) 8=
        8::6::2::d::e::R) : PositiveNineEightSixTwoCases U (d::e::R) := by
  have hStart : AlignedPaddedState U (8::6::2::d::e::R) 1 0 0 3 8 1 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step U (6::2::d::e::R) 1 0 0 3 8 1 5
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=12 ∧ s=0) ∨ (x=16 ∧ s=1) := by omega
  rcases hCases with ⟨hx12,hsZero⟩ | ⟨hx16,hsOne⟩
  · have hTwelve : Terminal16State (12::(B++[10])) 9 := by
      simpa only [hShape,hx12,List.cons_append] using hTerminal
    have hBTerminal : Terminal16State (B++[10]) 3 :=
      terminal16_normal_step (B++[10]) 9 12 hTwelve (by decide) (by decide)
    have hBState : AlignedPaddedState B (6::2::d::e::R) 1 0 0 5 8 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B (2::d::e::R) 1 0 0 5 8 0 1
        hBState (by intro he; cases he) (by decide) (by decide)
    have hLower : 3≤b+1 := by
      have hb := (terminal16_head_bounds (B++[10]) 3 hBTerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hb
    have hb4 : b=4 := by omega
    have htOne : t=1 := by omega
    have hFour : Terminal16State (4::(C++[10])) 3 := by
      simpa only [hShape2,hb4,List.cons_append] using hBTerminal
    have hCTerminal : Terminal16State (C++[10]) 1 :=
      terminal16_normal_step (C++[10]) 3 4 hFour (by decide) (by decide)
    have hCState : AlignedPaddedState C (2::d::e::R) 0 0 0 1 8 1 := by
      simpa only [htOne] using hAfter2
    obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step C (d::e::R) 0 0 0 1 8 1 1
        hCState (by intro he; cases he) (by decide) (by decide)
    have hUpper : c≤11 := by
      have hb := (terminal16_head_bounds (C++[10]) 1 hCTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons] using hb
    have hc10 : c=10 := by omega
    have hvOne : v=1 := by omega
    have hAState : AlignedPaddedState A (d::e::R) 1 0 0 1 8 1 := by
      simpa only [hvOne] using hAfter3
    have hTen : Terminal16State (10::(A++[10])) 1 := by
      simpa only [hShape3,hc10,List.cons_append] using hCTerminal
    have hATerminal : Terminal16State (A++[10]) 9 :=
      terminal16_normal_step (A++[10]) 1 10 hTen (by decide) (by decide)
    have hAr : exitCarry A.reverse 0=1 := hAState.source_reverse
    have hWord : U=12::4::10::A := by rw [hShape,hx12,hShape2,hb4,hShape3,hc10]
    have hAForward : exitCarry A 1=0 := by
      simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned U 1 0=5::10::1::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        8::6::2::paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hTail : paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=d::e::R :=
      (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
    exact ⟨A,hAState.source_bounded,hG,hAForward,Or.inl
      ⟨hWord,hAr,hATerminal,hTail⟩⟩
  · have hSixteen : Terminal16State (16::(B++[10])) 9 := by
      simpa only [hShape,hx16,List.cons_append] using hTerminal
    have hBTerminal : Terminal16State (B++[10]) 7 :=
      terminal16_normal_step (B++[10]) 9 16 hSixteen (by decide) (by decide)
    have hBState : AlignedPaddedState B (6::2::d::e::R) 1 0 0 5 8 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step B (2::d::e::R) 1 0 0 5 8 1 1
        hBState (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (b=10 ∧ t=0) ∨ (b=14 ∧ t=1) := by omega
    rcases hCases2 with ⟨hb10,htZero⟩ | ⟨hb14,htOne⟩
    · have hTen : Terminal16State (10::(C++[10])) 7 := by
        simpa only [hShape2,hb10,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10]) 3 :=
        terminal16_normal_step (C++[10]) 7 10 hTen (by decide) (by decide)
      have hCState : AlignedPaddedState C (2::d::e::R) 1 0 0 1 8 0 := by
        simpa only [htZero] using hAfter2
      obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step C (d::e::R) 1 0 0 1 8 0 1
          hCState (by intro he; cases he) (by decide) (by decide)
      have hLower : 3≤c+1 := by
        have hb := (terminal16_head_bounds (C++[10]) 3 hCTerminal).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hb
      have hc4 : c=4 := by omega
      have hvOne : v=1 := by omega
      have hAState : AlignedPaddedState A (d::e::R) 0 0 0 1 8 1 := by
        simpa only [hvOne] using hAfter3
      have hFour : Terminal16State (4::(A++[10])) 3 := by
        simpa only [hShape3,hc4,List.cons_append] using hCTerminal
      have hATerminal : Terminal16State (A++[10]) 1 :=
        terminal16_normal_step (A++[10]) 3 4 hFour (by decide) (by decide)
      have hAr : exitCarry A.reverse 0=1 := hAState.source_reverse
      have hWord : U=16::10::4::A := by rw [hShape,hx16,hShape2,hb10,hShape3,hc4]
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 0
      have hG : bounded G := hAState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned U 1 0=14::1::10::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          8::6::2::paddedScan G 1 0 (exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 8=d::e::R :=
        (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
      have hd : d=4 ∨ d=8 := by
        rcases hPair with hPair | hPair <;> omega
      exact False.elim (phase2_terminal_one_four_eight_impossible
        A (e::R) d hd (by intro he; cases he)
        hAState.source_bounded hG hAr hATerminal hTail)
    · have hFourteen : Terminal16State (14::(C++[10])) 7 := by
        simpa only [hShape2,hb14,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10]) 7 :=
        terminal16_normal_step (C++[10]) 7 14 hFourteen (by decide) (by decide)
      have hCState : AlignedPaddedState C (2::d::e::R) 1 0 0 1 8 1 := by
        simpa only [htOne] using hAfter2
      obtain ⟨c,A,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step C (d::e::R) 1 0 0 1 8 1 1
          hCState (by intro he; cases he) (by decide) (by decide)
      have hCases3 : (c=10 ∧ v=0) ∨ (c=14 ∧ v=1) := by omega
      rcases hCases3 with ⟨hc10,hvZero⟩ | ⟨hc14,hvOne⟩
      · have hAState : AlignedPaddedState A (d::e::R) 1 0 0 1 8 0 := by
          simpa only [hvZero] using hAfter3
        have hLiteral : Terminal16State (10::(A++[10])) 7 := by
          simpa only [hShape3,hc10,List.cons_append] using hCTerminal
        have hATerminal : Terminal16State (A++[10]) 3 :=
          terminal16_normal_step (A++[10]) 7 10 hLiteral (by decide) (by decide)
        have hAr : exitCarry A.reverse 0=0 := hAState.source_reverse
        have hWord : U=16::14::10::A := by
          rw [hShape,hx16,hShape2,hb14,hShape3,hc10]
        have hAForward : exitCarry A 1=0 := by
          simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
        let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
        have hG : bounded G := hAState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned U 1 0=14::10::1::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            8::6::2::paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 0 0 (1+exitCarry G.reverse 0) 8=d::e::R :=
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
        exact ⟨A,hAState.source_bounded,hG,hAForward,Or.inr (Or.inl
          ⟨hWord,hAr,hATerminal,hTail⟩)⟩
      · have hAState : AlignedPaddedState A (d::e::R) 1 0 0 1 8 1 := by
          simpa only [hvOne] using hAfter3
        have hLiteral : Terminal16State (14::(A++[10])) 7 := by
          simpa only [hShape3,hc14,List.cons_append] using hCTerminal
        have hATerminal : Terminal16State (A++[10]) 7 :=
          terminal16_normal_step (A++[10]) 7 14 hLiteral (by decide) (by decide)
        have hAr : exitCarry A.reverse 0=1 := hAState.source_reverse
        have hWord : U=16::14::14::A := by
          rw [hShape,hx16,hShape2,hb14,hShape3,hc14]
        have hAForward : exitCarry A 1=0 := by
          simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
        let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
        have hG : bounded G := hAState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned U 1 0=14::10::10::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            8::6::2::paddedScan G 1 0 (exitCarry G.reverse 0) 8=8::6::2::d::e::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 8=d::e::R :=
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2
        exact ⟨A,hAState.source_bounded,hG,hAForward,Or.inr (Or.inr
          ⟨hWord,hAr,hATerminal,hTail⟩)⟩

def PhaseTwoEightSixTwoCases (W Z : List Nat) : Prop :=
  (∃ U, W=12::12::10::11::U ∧ ZeroFiveEightSixTwoCase U Z) ∨
  (∃ U, W=12::12::10::15::U ∧ PositiveNineEightSixTwoCases U Z)

theorem phase2_four_cases_eight_six_two
    (W R : List Nat) (d e : Nat)
    (hPair : (d=4 ∧ e=5) ∨ (d=8 ∧ e=10)) (hR : R≠[])
    (hOld : PhaseTwoFourCases W (8::6::2::d::e::R)) :
    PhaseTwoEightSixTwoCases W (d::e::R) := by
  obtain ⟨U,hU,hImage,hForward,hCases⟩ := hOld
  rcases hCases with ⟨hWord,hReverse,hTerminal,hMap⟩ |
    ⟨hWord,hReverse,hTerminal,hMap⟩
  · exact Or.inl ⟨U,hWord,
      phase2_zero_five_eight_six_two U R d e hPair hR
        hU hImage hForward hReverse hTerminal hMap⟩
  · exact Or.inr ⟨U,hWord,
      phase2_positive_nine_eight_six_two U R d e hPair hR
        hU hImage hForward hReverse hTerminal hMap⟩

#print axioms phase2_zero_five_eight_six_two
#print axioms phase2_positive_nine_eight_six_two
#print axioms phase2_four_cases_eight_six_two
end B537PhaseTwoEightSixTwo
end UniformCapLeftTailDynamics
