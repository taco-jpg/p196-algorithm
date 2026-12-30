import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightSeventeenBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! Original raw26's seventeen/fifteen Q9 prefix restricts the SAME
extended phase8 source V to three correlated first-six words.
The exceptional16 marker and all remaining complete maps are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
open AlignedPaddedNineBoundary B537PhaseEightSeventeenBoundary
open B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightSeventeenFifteen

def SeventeenFifteenVResidual (X R : List Nat) : Prop :=
  ∃ T, bounded T ∧
    ((X=13::12::16::3::9::13::T ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) ∧
        exitCarry T.reverse 0=0 ∧ Terminal16State (T++[10]) 8 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=R) ∨
      (X=13::12::16::8::9::3::T ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) ∧
        exitCarry T.reverse 0=0 ∧ Terminal16State (T++[10]) 3 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 0 0
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8=R) ∨
      (X=13::12::16::8::9::7::T ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) ∧
        exitCarry T.reverse 0=1 ∧ Terminal16State (T++[10]) 7 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
          (5+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8=R))

theorem phase8_seventeen_fifteen_source_cases
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      15::13::10::12::17::15::R) :
    SeventeenFifteenVResidual X R := by
  have hStart : AlignedPaddedState X (15::13::10::12::17::15::R) 0 0 0 8 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (13::10::12::17::15::R) 0 0 0 8 8 1 7
      hStart (by intro hz; cases hz) (by decide) (by decide)
  have hx17 : x≤17 := by
    have hBound := (terminal16_head_bounds (X++[10]) 7 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hx13 : x=13 := by omega
  have hsOne : s=1 := by omega
  have hThirteen : Terminal16State (13::(A++[10])) 7 := by
    simpa only [hShape,hx13,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10]) 6 :=
    terminal16_normal_step (A++[10]) 7 13 hThirteen (by decide) (by decide)
  have hAState : AlignedPaddedState A (13::10::12::17::15::R) 1 0 0 7 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (10::12::17::15::R) 1 0 0 7 8 1 6
      hAState (by intro hz; cases hz) (by decide) (by decide)
  have ha16 : a≤16 := by
    have hBound := (terminal16_head_bounds (A++[10]) 6 hATerminal).2
    simpa only [hShape2,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have ha12 : a=12 := by omega
  have htOne : t=1 := by omega
  have hTwelve : Terminal16State (12::(D++[10])) 6 := by
    simpa only [hShape2,ha12,List.cons_append] using hATerminal
  have hDTerminal : Terminal16State (D++[10]) 6 :=
    terminal16_normal_step (D++[10]) 6 12 hTwelve (by decide) (by decide)
  have hDState : AlignedPaddedState D (10::12::17::15::R) 1 0 0 6 8 1 := by
    simpa only [htOne] using hAfter2
  obtain ⟨d,E,u,j,hShape3,_,hu,hj,hCell3,hAfter3⟩ :=
    aligned_padded_normal_step D (12::17::15::R) 1 0 0 6 8 1 4
      hDState (by intro hz; cases hz) (by decide) (by decide)
  have hCases3 : (d=11 ∧ u=1) ∨ (d=16 ∧ u=0) := by omega
  rcases hCases3 with ⟨hd11,huOne⟩ | ⟨hd16,huZero⟩
  · have hEleven : Terminal16State (11::(E++[10])) 6 := by
      simpa only [hShape3,hd11,List.cons_append] using hDTerminal
    have hETerminal : Terminal16State (E++[10]) 5 :=
      terminal16_normal_step (E++[10]) 6 11 hEleven (by decide) (by decide)
    have hEState : AlignedPaddedState E (12::17::15::R) 1 0 0 4 8 1 := by
      simpa only [huOne] using hAfter3
    obtain ⟨e,F,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E (17::15::R) 1 0 0 4 8 1 8
        hEState (by intro hz; cases hz) (by decide) (by decide)
    have he15 : e≤15 := by
      have hBound := (terminal16_head_bounds (E++[10]) 5 hETerminal).2
      simpa only [hShape4,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have he13 : e=13 := by omega
    have hvOne : v=1 := by omega
    have hThirteen2 : Terminal16State (13::(F++[10])) 5 := by
      simpa only [hShape4,he13,List.cons_append] using hETerminal
    have hFTerminal : Terminal16State (F++[10]) 8 :=
      terminal16_normal_step (F++[10]) 5 13 hThirteen2 (by decide) (by decide)
    have hFState : AlignedPaddedState F (17::15::R) 1 0 0 8 8 1 := by
      simpa only [hvOne] using hAfter4
    obtain ⟨f,H,w,g,v,i,hShape5,hf,hw,hg,hv,hi,hH,hHr,hSource5,
        hCell5,hHImage,hHImageReverse,hNineCases,hMapH⟩ :=
      aligned_padded_nine_step F (15::R) 1 0 0 8 8 1
        hFState (by intro hz; cases hz)
    have hCases5 :
        (f=14 ∧ w=0 ∧ g=9 ∧ i=0 ∧ v=0) ∨
        (f=18 ∧ w=1 ∧ g=18) := by
      rcases hNineCases with ⟨hg9,hi0,hv0⟩ | hg18
      · exact Or.inl ⟨by omega,by omega,hg9,hi0,hv0⟩
      · exact Or.inr ⟨by omega,by omega,hg18⟩
    rcases hCases5 with ⟨hf14,hwZero,hg9,hiZero,hvZero⟩ |
      ⟨hf18,hwOne,hg18⟩
    · have hFourteen : Terminal16State (14::(H++[10])) 8 := by
        simpa only [hShape5,hf14,List.cons_append] using hFTerminal
      have hHTerminal : Terminal16State (H++[10]) 6 :=
        terminal16_normal_step (H++[10]) 8 14 hFourteen (by decide) (by decide)
      have hHReverse : exitCarry H.reverse 0=0 := by
        simpa only [hwZero] using hHr
      have hHBound : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 0) := by
        simpa only [hf14,Nat.reduceAdd,Nat.reduceDiv] using hHImage
      have hHPort : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 0).reverse 0=0 := by
        simpa only [hf14,hvZero,Nat.reduceAdd,Nat.reduceDiv] using hHImageReverse
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 0) 0 0 9 8=15::R := by
        simpa only [hf14,hg9,hiZero,hvZero,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hMapH
      exact False.elim (terminal_six_zero_image_fifteen_impossible
        H R hH hHBound hHReverse hHPort hHTerminal hCut)
    · have hExcess : Terminal16State (18::(H++[10])) 8 := by
        simpa only [hShape5,hf18,List.cons_append] using hFTerminal
      have hHZero : exitCarry H.reverse 0=1 := by
        simpa only [hwOne] using hHr
      have hMono := phase8_exit_mono H.reverse 0 1 (by decide)
      have hOneBit : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
        (fun a ha => hH a (List.mem_reverse.mp ha))
      have hOne : exitCarry H.reverse 1=1 := by omega
      have hTailBound : bounded (H++[10]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hH a ha
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          subst a
          decide
      have hTailReverse : exitCarry (H++[10]).reverse 1=1 := by
        rw [List.reverse_append,exit_append]
        change exitCarry H.reverse 1=1
        exact hOne
      exact False.elim (terminal16_excess_reverse_impossible
        (H++[10]) 8 hExcess hTailBound hTailReverse)
  · have hMarked : Terminal16State (16::(E++[10])) 6 := by
      simpa only [hShape3,hd16,List.cons_append] using hDTerminal
    have hEState : AlignedPaddedState E (12::17::15::R) 1 0 0 4 8 0 := by
      simpa only [huZero] using hAfter3
    obtain ⟨e,F,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E (17::15::R) 1 0 0 4 8 0 8
        hEState (by intro hz; cases hz) (by decide) (by decide)
    have he8 : e≤8 := by omega
    have hMarked2 : Terminal16State (16::e::(F++[10])) 6 := by
      simpa only [hShape4,List.cons_append] using hMarked
    have hFTerminal : Terminal16State (F++[10]) (e+1) :=
      terminal16_excess_low_including_zero_step (F++[10]) 6 e he8 hMarked2
    have hCases4 : (e=3 ∧ v=1) ∨ (e=8 ∧ v=0) := by omega
    rcases hCases4 with ⟨he3,hvOne⟩ | ⟨he8,hvZero⟩
    · have hFFour : Terminal16State (F++[10]) 4 := by
        simpa only [he3,Nat.reduceAdd] using hFTerminal
      have hFState : AlignedPaddedState F (17::15::R) 0 0 0 8 8 1 := by
        simpa only [hvOne] using hAfter4
      obtain ⟨f,H,w,g,v,i,hShape5,hf,hw,hg,hv,hi,hH,hHr,hSource5,
          hCell5,hHImage,hHImageReverse,hNineCases,hMapH⟩ :=
        aligned_padded_nine_step F (15::R) 0 0 0 8 8 1
          hFState (by intro hz; cases hz)
      have hFirst : (f=9 ∨ f=14) ∧ w=1 ∧ g=9 ∧ i=0 ∧ v=0 := by
        rcases hNineCases with ⟨hg9,hi0,hv0⟩ | hg18
        · refine ⟨?_,by omega,hg9,hi0,hv0⟩
          omega
        · omega
      obtain ⟨hfCases,hwOne,hgNine,hiZero,hvZero⟩ := hFirst
      have hHReverse : exitCarry H.reverse 0=1 := by
        simpa only [hwOne] using hHr
      rcases hfCases with hf9 | hf14
      · have hNine : Terminal16State (9::(H++[10])) 4 := by
          simpa only [hShape5,hf9,List.cons_append] using hFFour
        have hHTerminal : Terminal16State (H++[10]) 5 :=
          terminal16_normal_step (H++[10]) 4 9 hNine (by decide) (by decide)
        have hHBound : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 0) := by
          simpa only [hf9,Nat.reduceAdd,Nat.reduceDiv] using hHImage
        have hHPort : exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 0).reverse 0=0 := by
          simpa only [hf9,hvZero,Nat.reduceAdd,Nat.reduceDiv] using hHImageReverse
        have hCut : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 0) 0 0 9 8=15::R := by
          simpa only [hf9,hgNine,hiZero,hvZero,Nat.reduceAdd,Nat.reduceDiv,
            Nat.reduceMod] using hMapH
        obtain ⟨T,hShape6,hT,hTImage,hTr,hTTerminal,hTMap⟩ :=
          terminal_five_zero_image_fifteen
            H R hH hHBound hHReverse hHPort hHTerminal hCut
        have hWord : X=13::12::16::3::9::13::T := by
          rw [hShape,hx13,hShape2,ha12,hShape3,hd16,hShape4,he3,
            hShape5,hf9,hShape6]
        exact ⟨T,hT,Or.inl ⟨hWord,hTImage,hTr,hTTerminal,hTMap⟩⟩
      · have hExcess : Terminal16State (14::(H++[10])) 4 := by
          simpa only [hShape5,hf14,List.cons_append] using hFFour
        exact False.elim
          (phase8_excess_four_positive_zero_impossible H hH hExcess hHReverse)
    · have hFNine : Terminal16State (F++[10]) 9 := by
        simpa only [he8,Nat.reduceAdd] using hFTerminal
      have hFState : AlignedPaddedState F (17::15::R) 0 0 0 8 8 0 := by
        simpa only [hvZero] using hAfter4
      obtain ⟨f,H,w,g,v,i,hShape5,hf,hw,hg,hv,hi,hH,hHr,hSource5,
          hCell5,hHImage,hHImageReverse,hNineCases,hMapH⟩ :=
        aligned_padded_nine_step F (15::R) 0 0 0 8 8 0
          hFState (by intro hz; cases hz)
      have hLower : 9≤f+1 := by
        have hBound := (terminal16_head_bounds (F++[10]) 9 hFNine).1
        simpa only [hShape5,List.cons_append,List.headD_cons] using hBound
      have hFacts : f=9 ∧ w=0 ∧ g=18 := by
        rcases hNineCases with ⟨hg9,hi0,hv0⟩ | hg18
        · omega
        · exact ⟨by omega,by omega,hg18⟩
      obtain ⟨hf9,hwZero,hg18⟩ := hFacts
      have hNine : Terminal16State (9::(H++[10])) 9 := by
        simpa only [hShape5,hf9,List.cons_append] using hFNine
      have hHTerminal : Terminal16State (H++[10]) 0 :=
        terminal16_normal_step (H++[10]) 9 9 hNine (by decide) (by decide)
      have hHReverse : exitCarry H.reverse 0=0 := by
        simpa only [hwZero] using hHr
      have hHBound : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned H 0 0) := by
        simpa only [hf9,Nat.reduceAdd,Nat.reduceDiv] using hHImage
      have hHPort : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned H 0 0).reverse 0=v := by
        simpa only [hf9,Nat.reduceAdd,Nat.reduceDiv] using hHImageReverse
      have hForward : (18+i)/10=1 := by omega
      have hPad : (18+v)%10=8+v := by omega
      have hCutV : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned H 0 0) 1 0 (8+v) 8=
          15::R := by
        simpa only [hf9,hg18,Nat.reduceAdd,Nat.reduceDiv,hForward,hPad] using hMapH
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned H 0 0) 1 0
          (8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 0).reverse 0) 8=
          15::R := by
        simpa only [hHPort] using hCutV
      have hHState : AlignedPaddedState H (15::R) 0 0 0 9 8 0 :=
        { source_bounded := hH
          image_bounded := hHBound
          low_bit := by decide
          high_bit := by decide
          reflected_bit := by decide
          source_reverse := hHReverse
          source_reverse_bit := by decide
          scan := ⟨1,8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 0).reverse 0,
            by decide,by omega,hCut⟩ }
      obtain ⟨a,T,s,k6,hShape6,_,hs,hk6,hCell6,hAfter6⟩ :=
        aligned_padded_normal_step H R 0 0 0 9 8 0 6 hHState hR
          (by decide) (by decide)
      have hCases6 : (a=3 ∧ s=0) ∨ (a=7 ∧ s=1) := by omega
      let G := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
      have hG : bounded G := hAfter6.image_bounded
      have hGbit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hGcases : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      rcases hCases6 with ⟨ha3,hsZero⟩ | ⟨ha7,hsOne⟩
      · have hTr : exitCarry T.reverse 0=0 := by
          simpa only [hsZero] using hAfter6.source_reverse
        have hThree : Terminal16State (3::(T++[10])) 0 := by
          simpa only [hShape6,ha3,List.cons_append] using hHTerminal
        have hTTerminal : Terminal16State (T++[10]) 3 :=
          terminal16_normal_step (T++[10]) 0 3 hThree (by decide) (by decide)
        have hAlign : N152CarrySeparation.NeutralRunInverse.aligned H 0 0=6::G := by
          simp only [hShape6,ha3,aligned_cons,hTr,G,Nat.reduceAdd,
            Nat.reduceDiv,Nat.reduceMod]
        have hFull : 15::paddedScan G 0 0 (6+exitCarry G.reverse 0) 8=15::R := by
          rcases hGcases with hG0 | hG1
          · simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hG0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
          · simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hG1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        have hWord : X=13::12::16::8::9::3::T := by
          rw [hShape,hx13,hShape2,ha12,hShape3,hd16,hShape4,he8,
            hShape5,hf9,hShape6,ha3]
        exact ⟨T,hAfter6.source_bounded,
          Or.inr (Or.inl ⟨hWord,hG,hTr,hTTerminal,(List.cons.inj hFull).2⟩)⟩
      · have hTr : exitCarry T.reverse 0=1 := by
          simpa only [hsOne] using hAfter6.source_reverse
        have hSeven : Terminal16State (7::(T++[10])) 0 := by
          simpa only [hShape6,ha7,List.cons_append] using hHTerminal
        have hTTerminal : Terminal16State (T++[10]) 7 :=
          terminal16_normal_step (T++[10]) 0 7 hSeven (by decide) (by decide)
        have hAlign : N152CarrySeparation.NeutralRunInverse.aligned H 0 0=15::G := by
          simp only [hShape6,ha7,aligned_cons,hTr,G,Nat.reduceAdd,
            Nat.reduceDiv,Nat.reduceMod]
        have hFull : 15::paddedScan G 1 0 (5+exitCarry G.reverse 0) 8=15::R := by
          rcases hGcases with hG0 | hG1
          · simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hG0,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
          · simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hG1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
        have hWord : X=13::12::16::8::9::7::T := by
          rw [hShape,hx13,hShape2,ha12,hShape3,hd16,hShape4,he8,
            hShape5,hf9,hShape6,ha7]
        exact ⟨T,hAfter6.source_bounded,
          Or.inr (Or.inr ⟨hWord,hG,hTr,hTTerminal,(List.cons.inj hFull).2⟩)⟩

#print axioms phase8_seventeen_fifteen_source_cases
end B537PhaseEightSeventeenFifteen
end UniformCapLeftTailDynamics
