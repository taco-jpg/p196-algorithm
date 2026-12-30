import P196.UniformCapLeftTailDynamics.RootEightB537OpeningTwelveTwelveTen
import P196.UniformCapLeftTailDynamics.RootEightB537OpeningLowOneEightTenTenExclusion

/-! Exclude opening target12,12,10,11,6,10,10 with a further target.
All terminal markers and scans belong to the same closing source.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537OpeningTwelveTwelveTen B537OpeningElevenTailObstructions
open B537OpeningLowOneEightTenTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningElevenSixTenTenExclusion

theorem opening_twelve_twelve_ten_eleven_six_ten_ten_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        12::12::10::11::6::10::10::R) : False := by
  obtain ⟨A,hA,hCases⟩ := opening_twelve_twelve_ten X (11::6::10::10::R)
    (by intro he; cases he) hX hImage hReverse hTerminal hMap
  rcases hCases with ⟨hWord,hAImage,hAr,hAMarked,hCut⟩ |
    ⟨hWord,hAImage,hAr,hATerminal,hCut⟩ |
    ⟨hWord,hAImage,hAr,hATerminal,hCut⟩ |
    ⟨hWord,hAImage,hAr,hATerminal,hCut⟩
  · have hStart : AlignedPaddedState A (11::6::10::10::R) 1 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hCut⟩ }
    obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step A (6::10::10::R) 1 1 0 6 2 0 5 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hFirstCases : (x=2 ∧ s=0) ∨ (x=6 ∧ s=1) := by omega
    rcases hFirstCases with ⟨hx2,hsZero⟩ | ⟨hx6,hsOne⟩
    · have hMarked : Terminal16State (13::2::(B++[10,13])) 3 := by
        simpa only [hShape,hx2,List.cons_append] using hAMarked
      have hBTerminal : Terminal16State (B++[10,13]) 3 :=
        terminal16_excess_low_step (B++[10,13]) 3 2
          (by decide) (by decide) hMarked
      have hBState : AlignedPaddedState B (6::10::10::R) 0 1 0 5 2 0 := by
        simpa only [hsZero] using hAfter
      obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step B (10::10::R) 0 1 0 5 2 0 1 hBState
          (by intro he; cases he) (by decide) (by decide)
      have hLower : 3≤b+1 := by
        have hh := (terminal16_head_bounds (B++[10,13]) 3 hBTerminal).1
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      have hb5 : b=5 := by omega
      have htZero : t=0 := by omega
      have hCState : AlignedPaddedState C (10::10::R) 0 1 0 1 2 0 := by
        simpa only [htZero] using hAfter2
      have hFive : Terminal16State (5::(C++[10,13])) 3 := by
        simpa only [hShape2,hb5,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10,13]) 2 :=
        terminal16_normal_step (C++[10,13]) 3 5 hFive (by decide) (by decide)
      have hCr : exitCarry C.reverse 1=0 := hCState.source_reverse
      have hAWord : A=2::5::C := by rw [hShape,hx2,hShape2,hb5]
      let G := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
      have hG : bounded G := hCState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned A 1 1=5::10::G := by
        simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          11::6::paddedScan G 1 0 (exitCarry G.reverse 0) 2=11::6::10::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
      have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 2=10::10::R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact opening_zero_small_terminal_ten_ten_impossible C R 2 (by decide)
        hCState.source_bounded hG hCr hCTerminal hTail
    · have hMarked : Terminal16State (13::6::(B++[10,13])) 3 := by
        simpa only [hShape,hx6,List.cons_append] using hAMarked
      have hBTerminal : Terminal16State (B++[10,13]) 7 :=
        terminal16_excess_low_step (B++[10,13]) 3 6
          (by decide) (by decide) hMarked
      have hBState : AlignedPaddedState B (6::10::10::R) 0 1 0 5 2 1 := by
        simpa only [hsOne] using hAfter
      obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step B (10::10::R) 0 1 0 5 2 1 1 hBState
          (by intro he; cases he) (by decide) (by decide)
      have hSecondCases : (b=10 ∧ t=1) ∨ (b=15 ∧ t=0) := by omega
      rcases hSecondCases with ⟨hb10,htOne⟩ | ⟨hb15,htZero⟩
      · have hCState : AlignedPaddedState C (10::10::R) 1 1 0 1 2 1 := by
          simpa only [htOne] using hAfter2
        have hLiteral : Terminal16State (10::(C++[10,13])) 7 := by
          simpa only [hShape2,hb10,List.cons_append] using hBTerminal
        have hCTerminal : Terminal16State (C++[10,13]) 3 :=
          terminal16_normal_step (C++[10,13]) 7 10 hLiteral (by decide) (by decide)
        have hCr : exitCarry C.reverse 1=1 := hCState.source_reverse
        have hAWord : A=6::10::C := by rw [hShape,hx6,hShape2,hb10]
        let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
        have hG : bounded G := hCState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned A 1 1=14::1::G := by
          simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            11::6::paddedScan G 0 0 (1+exitCarry G.reverse 0) 2=11::6::10::10::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        have hTail : paddedScan G 0 0 (1+exitCarry G.reverse 0) 2=10::10::R :=
          (List.cons.inj (List.cons.inj hFull).2).2
        exact opening_positive_small_low_one_ten_impossible C (10::R) 3
          (by decide) (by intro he; cases he)
          hCState.source_bounded hG hCr hCTerminal hTail
      · have hCState : AlignedPaddedState C (10::10::R) 1 1 0 1 2 0 := by
          simpa only [htZero] using hAfter2
        have hLiteral : Terminal16State (15::(C++[10,13])) 7 := by
          simpa only [hShape2,hb15,List.cons_append] using hBTerminal
        have hCTerminal : Terminal16State (C++[10,13]) 8 :=
          terminal16_normal_step (C++[10,13]) 7 15 hLiteral (by decide) (by decide)
        have hCr : exitCarry C.reverse 1=0 := hCState.source_reverse
        have hAWord : A=6::15::C := by rw [hShape,hx6,hShape2,hb15]
        let G := N152CarrySeparation.NeutralRunInverse.aligned C 1 1
        have hG : bounded G := hCState.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned A 1 1=14::10::G := by
          simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun q hq => hG q (List.mem_reverse.mp hq))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            11::6::paddedScan G 1 0 (exitCarry G.reverse 0) 2=11::6::10::10::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
              hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 2=10::10::R :=
          (List.cons.inj (List.cons.inj hFull).2).2
        exact opening_zero_terminal_eight_low_one_ten_ten_impossible
          C R hR hCState.source_bounded hG hCr hCTerminal hTail
  · have hStart : AlignedPaddedState A (11::6::10::10::R) 0 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨1,5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
          by decide,by omega,hCut⟩ }
    obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step A (6::10::10::R) 0 1 0 6 2 0 5 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hFirstCases : (x=2 ∧ s=1) ∨ (x=7 ∧ s=0) := by omega
    rcases hFirstCases with ⟨hx2,hsOne⟩ | ⟨hx7,hsZero⟩
    · have hTwo : Terminal16State (2::(B++[10,13])) 2 := by
        simpa only [hShape,hx2,List.cons_append] using hATerminal
      have hBTerminal : Terminal16State (B++[10,13]) 0 :=
        terminal16_normal_step (B++[10,13]) 2 2 hTwo (by decide) (by decide)
      have hBState : AlignedPaddedState B (6::10::10::R) 0 1 0 5 2 1 := by
        simpa only [hsOne] using hAfter
      have hBr : exitCarry B.reverse 1=1 := hBState.source_reverse
      have hAWord : A=2::B := by rw [hShape,hx2]
      let G := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
      have hG : bounded G := hBState.image_bounded
      have hAlign : N152CarrySeparation.NeutralRunInverse.aligned A 0 1=5::G := by
        simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hBr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          11::paddedScan G 0 0 (5+exitCarry G.reverse 0) 2=11::6::10::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
      have hTail : paddedScan G 0 0 (5+exitCarry G.reverse 0) 2=6::10::10::R :=
        (List.cons.inj hFull).2
      exact opening_zero_terminal_positive_one_above_impossible
        B (10::10::R) 0 5 (by decide) (by intro he; cases he)
        hBState.source_bounded hG hBr hBTerminal hTail
    · have hSeven : Terminal16State (7::(B++[10,13])) 2 := by
        simpa only [hShape,hx7,List.cons_append] using hATerminal
      have hBTerminal : Terminal16State (B++[10,13]) 5 :=
        terminal16_normal_step (B++[10,13]) 2 7 hSeven (by decide) (by decide)
      have hBState : AlignedPaddedState B (6::10::10::R) 0 1 0 5 2 0 := by
        simpa only [hsZero] using hAfter
      obtain ⟨b,C,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step B (10::10::R) 0 1 0 5 2 0 1 hBState
          (by intro he; cases he) (by decide) (by decide)
      have hLower : 5≤b+1 := by
        have hh := (terminal16_head_bounds (B++[10,13]) 5 hBTerminal).1
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      have hb5 : b=5 := by omega
      have htZero : t=0 := by omega
      have hCState : AlignedPaddedState C (10::10::R) 0 1 0 1 2 0 := by
        simpa only [htZero] using hAfter2
      have hFive : Terminal16State (5::(C++[10,13])) 5 := by
        simpa only [hShape2,hb5,List.cons_append] using hBTerminal
      have hCTerminal : Terminal16State (C++[10,13]) 0 :=
        terminal16_normal_step (C++[10,13]) 5 5 hFive (by decide) (by decide)
      have hCr : exitCarry C.reverse 1=0 := hCState.source_reverse
      have hAWord : A=7::5::C := by rw [hShape,hx7,hShape2,hb5]
      let G := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
      have hG : bounded G := hCState.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned A 0 1=14::10::G := by
        simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun q hq => hG q (List.mem_reverse.mp hq))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull :
          11::6::paddedScan G 1 0 (exitCarry G.reverse 0) 2=11::6::10::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
      have hTail : paddedScan G 1 0 (exitCarry G.reverse 0) 2=10::10::R :=
        (List.cons.inj (List.cons.inj hFull).2).2
      exact opening_zero_small_terminal_ten_ten_impossible C R 0 (by decide)
        hCState.source_bounded hG hCr hCTerminal hTail
  · have hStart : AlignedPaddedState A (11::6::10::10::R) 1 1 0 6 2 1 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨0,6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hCut⟩ }
    obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step A (6::10::10::R) 1 1 0 6 2 1 5 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hUpper : x≤13 := by
      have hh := (terminal16_head_bounds (A++[10,13]) 3 hATerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    have hx12 : x=12 := by omega
    have hsZero : s=0 := by omega
    have hTwelve : Terminal16State (12::(B++[10,13])) 3 := by
      simpa only [hShape,hx12,List.cons_append] using hATerminal
    have hBTerminal : Terminal16State (B++[10,13]) 9 :=
      terminal16_normal_step (B++[10,13]) 3 12 hTwelve (by decide) (by decide)
    have hBState : AlignedPaddedState B (6::10::10::R) 1 1 0 5 2 0 := by
      simpa only [hsZero] using hAfter
    have hBr : exitCarry B.reverse 1=0 := hBState.source_reverse
    have hAWord : A=12::B := by rw [hShape,hx12]
    let G := N152CarrySeparation.NeutralRunInverse.aligned B 1 1
    have hG : bounded G := hBState.image_bounded
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned A 1 1=5::G := by
      simp only [hAWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hBr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        11::paddedScan G 0 0 (5+exitCarry G.reverse 0) 2=11::6::10::10::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
    have hTail : paddedScan G 0 0 (5+exitCarry G.reverse 0) 2=6::10::10::R :=
      (List.cons.inj hFull).2
    exact opening_zero_terminal_nine_low_one_six_impossible B (10::10::R)
      hBState.source_bounded hG hBr hBTerminal hTail
  · have hStart : AlignedPaddedState A (11::6::10::10::R) 1 1 0 6 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨1,5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0,
          by decide,by omega,hCut⟩ }
    obtain ⟨x,B,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step A (6::10::10::R) 1 1 0 6 2 0 5 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hLower : 8≤x+1 := by
      have hh := (terminal16_head_bounds (A++[10,13]) 8 hATerminal).1
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    omega

#print axioms opening_twelve_twelve_ten_eleven_six_ten_ten_impossible
end B537OpeningElevenSixTenTenExclusion
end UniformCapLeftTailDynamics
