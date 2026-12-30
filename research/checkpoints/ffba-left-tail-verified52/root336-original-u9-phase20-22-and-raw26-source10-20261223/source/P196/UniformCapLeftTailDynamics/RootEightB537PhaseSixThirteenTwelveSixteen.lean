import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixSixteenBoundary

/-! Corrected complete phase6 restriction for original raw26.
The surviving Q5 prefix is[3,7,13,9]; its aligned prefix[7,15,6,9]
leaves a positive tail-image carry and outer inlet0/pad0.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open AlignedPaddedTenBoundary B537PhaseSixSixteenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseSixThirteenTwelveSixteen

def PhaseSixFourResidual (X R : List Nat) : Prop :=
  ∃ A, X=3::7::13::9::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=0 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0=1 ∧
    Terminal16State (A++[10,13]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=R

theorem phase6_thirteen_twelve_sixteen_four
    (X R : List Nat) (z : Nat) (hz : z=3 ∨ z=8)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
      8::13::12::16::z::R) :
    PhaseSixFourResidual X (z::R) := by
  have hStart : AlignedPaddedState X (8::13::12::16::z::R) 1 1 0 1 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (13::12::16::z::R) 1 1 0 1 2 0 7
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=0) ∨ (x=7 ∧ s=1) := by omega
  rcases hCases with ⟨hx3,hsZero⟩ | ⟨hx7,hsOne⟩
  · have hThree : Terminal16State (3::(A++[10,13])) 1 := by
      simpa only [hShape,hx3,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 2 :=
      terminal16_normal_step (A++[10,13]) 1 3 hThree (by decide) (by decide)
    have hAState : AlignedPaddedState A (13::12::16::z::R) 0 1 0 7 2 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (12::16::z::R) 0 1 0 7 2 0 6
        hAState (by intro he; cases he) (by decide) (by decide)
    have hCases2 : (a=3 ∧ t=0) ∨ (a=7 ∧ t=1) := by omega
    rcases hCases2 with ⟨ha3,htZero⟩ | ⟨ha7,htOne⟩
    · have hThree2 : Terminal16State (3::(D++[10,13])) 2 := by
        simpa only [hShape2,ha3,List.cons_append] using hATerminal
      have hDTerminal : Terminal16State (D++[10,13]) 1 :=
        terminal16_normal_step (D++[10,13]) 2 3 hThree2 (by decide) (by decide)
      have hDState : AlignedPaddedState D (12::16::z::R) 0 1 0 6 2 0 := by
        simpa only [htZero] using hAfter2
      obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step D (16::z::R) 0 1 0 6 2 0 6
          hDState (by intro he; cases he) (by decide) (by decide)
      have hCases3 : (c=3 ∧ u=0) ∨ (c=7 ∧ u=1) := by omega
      rcases hCases3 with ⟨hc3,huZero⟩ | ⟨hc7,huOne⟩
      · have hThree3 : Terminal16State (3::(E++[10,13])) 1 := by
          simpa only [hShape3,hc3,List.cons_append] using hDTerminal
        have hETerminal : Terminal16State (E++[10,13]) 2 :=
          terminal16_normal_step (E++[10,13]) 1 3 hThree3 (by decide) (by decide)
        have hEState : AlignedPaddedState E (16::z::R) 0 1 0 6 2 0 := by
          simpa only [huZero] using hAfter3
        obtain ⟨e,H,v,hShape4,he,hv,hH,hHr,hSource4,hCell4,
            hHImage,hHPort,hMapH⟩ :=
          aligned_padded_ten_step E (z::R) 0 1 0 6 2 0
            hEState (by intro he; cases he)
        have he4 : e=4 := by omega
        have hvOne : v=1 := by omega
        have hFour : Terminal16State (4::(H++[10,13])) 2 := by
          simpa only [hShape4,he4,List.cons_append] using hETerminal
        have hHTerminal : Terminal16State (H++[10,13]) 2 :=
          terminal16_normal_step (H++[10,13]) 2 4 hFour (by decide) (by decide)
        have hHReverse : exitCarry H.reverse 1=1 := by
          simpa only [hvOne] using hHr
        have hHBound : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) := by
          simpa only [he4,Nat.reduceAdd,Nat.reduceDiv] using hHImage
        have hHImageReverse : exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 1).reverse 0=1 := by
          simpa only [he4,Nat.reduceAdd,Nat.reduceDiv] using hHPort
        have hCut : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned H 0 1) 0 0 0 2=z::R := by
          simpa only [he4,Nat.reduceAdd,Nat.reduceDiv] using hMapH
        exact False.elim (terminal_two_positive_image_three_eight_impossible
          H R z hz hH hHBound hHReverse hHImageReverse hHTerminal hCut)
      · have hEr : exitCarry E.reverse 1=1 := by
          simpa only [huOne] using hAfter3.source_reverse
        let G := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
        have hG : bounded G := hAfter3.image_bounded
        have hWord : X=3::3::7::E := by
          rw [hShape,hx3,hShape2,ha3,hShape3,hc7]
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 1 1=7::6::15::G := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
            hEr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
          (fun y hy => hG y (List.mem_reverse.mp hy))
        have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
        have hFull :
            8::13::12::paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=
              8::13::12::16::z::R := by
          rcases hPort with hPort | hPort
          all_goals
            simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
              exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
        exact False.elim (outer_one_base_five_sixteen_impossible G (z::R) hG
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2)
    · have hSeven : Terminal16State (7::(D++[10,13])) 2 := by
        simpa only [hShape2,ha7,List.cons_append] using hATerminal
      have hDTerminal : Terminal16State (D++[10,13]) 5 :=
        terminal16_normal_step (D++[10,13]) 2 7 hSeven (by decide) (by decide)
      have hDState : AlignedPaddedState D (12::16::z::R) 0 1 0 6 2 1 := by
        simpa only [htOne] using hAfter2
      obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step D (16::z::R) 0 1 0 6 2 1 6
          hDState (by intro he; cases he) (by decide) (by decide)
      have hc15 : c≤15 := by
        have hBound := (terminal16_head_bounds (D++[10,13]) 5 hDTerminal).2
        simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      have hc13 : c=13 := by omega
      have huZero : u=0 := by omega
      have hThirteen : Terminal16State (13::(E++[10,13])) 5 := by
        simpa only [hShape3,hc13,List.cons_append] using hDTerminal
      have hETerminal : Terminal16State (E++[10,13]) 8 :=
        terminal16_normal_step (E++[10,13]) 5 13 hThirteen (by decide) (by decide)
      have hEState : AlignedPaddedState E (16::z::R) 1 1 0 6 2 0 := by
        simpa only [huZero] using hAfter3
      obtain ⟨e,H,v,hShape4,he,hv,hH,hHr,hSource4,hCell4,
          hHImage,hHPort,hMapH⟩ :=
        aligned_padded_ten_step E (z::R) 1 1 0 6 2 0
          hEState (by intro he; cases he)
      have hLower : 8≤e+1 := by
        have hBound := (terminal16_head_bounds (E++[10,13]) 8 hETerminal).1
        simpa only [hShape4,List.cons_append,List.headD_cons] using hBound
      have he9 : e=9 := by omega
      have hvZero : v=0 := by omega
      have hNine : Terminal16State (9::(H++[10,13])) 8 := by
        simpa only [hShape4,he9,List.cons_append] using hETerminal
      have hHTerminal : Terminal16State (H++[10,13]) 1 :=
        terminal16_normal_step (H++[10,13]) 8 9 hNine (by decide) (by decide)
      have hHReverse : exitCarry H.reverse 1=0 := by
        simpa only [hvZero] using hHr
      have hHBound : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 1) := by
        simpa only [he9,Nat.reduceAdd,Nat.reduceDiv] using hHImage
      have hHImageReverse : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 1).reverse 0=1 := by
        simpa only [he9,Nat.reduceAdd,Nat.reduceDiv] using hHPort
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned H 1 1) 0 0 0 2=z::R := by
        simpa only [he9,Nat.reduceAdd,Nat.reduceDiv] using hMapH
      have hWord : X=3::7::13::9::H := by
        rw [hShape,hx3,hShape2,ha7,hShape3,hc13,hShape4,he9]
      exact ⟨H,hWord,hH,hHBound,hHReverse,hHImageReverse,hHTerminal,hCut⟩
  · have hSeven : Terminal16State (7::(A++[10,13])) 1 := by
      simpa only [hShape,hx7,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 6 :=
      terminal16_normal_step (A++[10,13]) 1 7 hSeven (by decide) (by decide)
    have hAState : AlignedPaddedState A (13::12::16::z::R) 0 1 0 7 2 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (12::16::z::R) 0 1 0 7 2 1 6
        hAState (by intro he; cases he) (by decide) (by decide)
    have ha16 : a≤16 := by
      have hBound := (terminal16_head_bounds (A++[10,13]) 6 hATerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have ha13 : a=13 := by omega
    have htZero : t=0 := by omega
    have hThirteen : Terminal16State (13::(D++[10,13])) 6 := by
      simpa only [hShape2,ha13,List.cons_append] using hATerminal
    have hDTerminal : Terminal16State (D++[10,13]) 7 :=
      terminal16_normal_step (D++[10,13]) 6 13 hThirteen (by decide) (by decide)
    have hDState : AlignedPaddedState D (12::16::z::R) 1 1 0 6 2 0 := by
      simpa only [htZero] using hAfter2
    obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step D (16::z::R) 1 1 0 6 2 0 6
        hDState (by intro he; cases he) (by decide) (by decide)
    have hLower : 7≤c+1 := by
      have hBound := (terminal16_head_bounds (D++[10,13]) 7 hDTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hBound
    have hc7 : c=7 := by omega
    have huZero : u=0 := by omega
    have hEr : exitCarry E.reverse 1=0 := by
      simpa only [huZero] using hAfter3.source_reverse
    let G := N152CarrySeparation.NeutralRunInverse.aligned E 0 1
    have hG : bounded G := hAfter3.image_bounded
    have hWord : X=7::13::7::E := by
      rw [hShape,hx7,hShape2,ha13,hShape3,hc7]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=16::6::15::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hEr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        8::13::12::paddedScan G 1 0 (5+exitCarry G.reverse 0) 2=
          8::13::12::16::z::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact False.elim (outer_one_base_five_sixteen_impossible G (z::R) hG
      (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2)

#print axioms phase6_thirteen_twelve_sixteen_four
end B537PhaseSixThirteenTwelveSixteen
end UniformCapLeftTailDynamics
