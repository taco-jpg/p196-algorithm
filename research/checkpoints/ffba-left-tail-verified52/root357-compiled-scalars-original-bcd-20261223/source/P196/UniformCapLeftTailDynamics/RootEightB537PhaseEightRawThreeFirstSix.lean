import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Direct complete phase8 restriction for the raw3 Q9 prefix.
The source is the actual extended V=U++[4], not Q7 itself.
The literal source terminal suffix[10] is retained throughout.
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
namespace B537PhaseEightRawThreeFirstSix

private theorem terminal_nine_eight_impossible
    (X R : List Nat) (hR : R≠[])
    (hTerminal : Terminal16State (X++[10]) 9)
    (hState : AlignedPaddedState X (8::R) 1 0 0 4 8 0) : False := by
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,_⟩ :=
    aligned_padded_normal_step X R 1 0 0 4 8 0 4
      hState hR (by decide) (by decide)
  have hLower : 9≤x+1 := by
    have hBound := (terminal16_head_bounds (X++[10]) 9 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hBound
  omega

private theorem sixteen_excess_ten_ten_eight_impossible
    (X R : List Nat) (hR : R≠[])
    (hTerminal : Terminal16State (16::(X++[10])) 6)
    (hState : AlignedPaddedState X (10::10::8::R) 1 0 0 4 8 0) : False := by
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::8::R) 1 0 0 4 8 0 6
      hState (by intro hz; cases hz) (by decide) (by decide)
  have hx8 : x≤8 := by omega
  have hMarked : Terminal16State (16::x::(A++[10])) 6 := by
    simpa only [hShape,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10]) (x+1) :=
    terminal16_excess_low_including_zero_step (A++[10]) 6 x hx8 hMarked
  have hCases : (x=2 ∧ s=1) ∨ (x=7 ∧ s=0) := by omega
  rcases hCases with ⟨hx2,hsOne⟩ | ⟨hx7,hsZero⟩
  · have hAThree : Terminal16State (A++[10]) 3 := by
      simpa only [hx2,Nat.reduceAdd] using hATerminal
    have hAState : AlignedPaddedState A (10::8::R) 0 0 0 6 8 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (8::R) 0 0 0 6 8 1 4
        hAState (by intro hz; cases hz) (by decide) (by decide)
    have ha13 : a≤13 := by
      have hBound := (terminal16_head_bounds (A++[10]) 3 hAThree).2
      simpa only [hShape2,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have ha12 : a=12 := by omega
    have htZero : t=0 := by omega
    have hTwelve : Terminal16State (12::(D++[10])) 3 := by
      simpa only [hShape2,ha12,List.cons_append] using hAThree
    have hDNine : Terminal16State (D++[10]) 9 :=
      terminal16_normal_step (D++[10]) 3 12 hTwelve (by decide) (by decide)
    have hDState : AlignedPaddedState D (8::R) 1 0 0 4 8 0 := by
      simpa only [htZero] using hAfter2
    exact terminal_nine_eight_impossible D R hR hDNine hDState
  · have hAEight : Terminal16State (A++[10]) 8 := by
      simpa only [hx7,Nat.reduceAdd] using hATerminal
    have hAState : AlignedPaddedState A (10::8::R) 0 0 0 6 8 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,_⟩ :=
      aligned_padded_normal_step A (8::R) 0 0 0 6 8 0 4
        hAState (by intro hz; cases hz) (by decide) (by decide)
    have hLower : 8≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10]) 8 hAEight).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    omega

def FirstSixResidual (X R : List Nat) : Prop :=
  ∃ A, X=13::12::11::12::11::11::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
    exitCarry A.reverse 0=1 ∧ Terminal16State (A++[10]) 7 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R

theorem phase8_raw_three_first_six
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      15::13::10::10::10::8::R) :
    FirstSixResidual X R := by
  have hStart : AlignedPaddedState X (15::13::10::10::10::8::R) 0 0 0 8 8 1 :=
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
    aligned_padded_normal_step X (13::10::10::10::8::R) 0 0 0 8 8 1 7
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
  have hAState : AlignedPaddedState A (13::10::10::10::8::R) 1 0 0 7 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (10::10::10::8::R) 1 0 0 7 8 1 6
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
  have hDState : AlignedPaddedState D (10::10::10::8::R) 1 0 0 6 8 1 := by
    simpa only [htOne] using hAfter2
  obtain ⟨d,E,u,j,hShape3,_,hu,hj,hCell3,hAfter3⟩ :=
    aligned_padded_normal_step D (10::10::8::R) 1 0 0 6 8 1 4
      hDState (by intro hz; cases hz) (by decide) (by decide)
  have hCases3 : (d=11 ∧ u=1) ∨ (d=16 ∧ u=0) := by omega
  rcases hCases3 with ⟨hd11,huOne⟩ | ⟨hd16,huZero⟩
  · have hEleven : Terminal16State (11::(E++[10])) 6 := by
      simpa only [hShape3,hd11,List.cons_append] using hDTerminal
    have hETerminal : Terminal16State (E++[10]) 5 :=
      terminal16_normal_step (E++[10]) 6 11 hEleven (by decide) (by decide)
    have hEState : AlignedPaddedState E (10::10::8::R) 1 0 0 4 8 1 := by
      simpa only [huOne] using hAfter3
    obtain ⟨e,F,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E (10::8::R) 1 0 0 4 8 1 6
        hEState (by intro hz; cases hz) (by decide) (by decide)
    have he15 : e≤15 := by
      have hBound := (terminal16_head_bounds (E++[10]) 5 hETerminal).2
      simpa only [hShape4,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have he12 : e=12 := by omega
    have hvOne : v=1 := by omega
    have hTwelve2 : Terminal16State (12::(F++[10])) 5 := by
      simpa only [hShape4,he12,List.cons_append] using hETerminal
    have hFTerminal : Terminal16State (F++[10]) 7 :=
      terminal16_normal_step (F++[10]) 5 12 hTwelve2 (by decide) (by decide)
    have hFState : AlignedPaddedState F (10::8::R) 1 0 0 6 8 1 := by
      simpa only [hvOne] using hAfter4
    obtain ⟨f,H,w,k5,hShape5,_,hw,hk5,hCell5,hAfter5⟩ :=
      aligned_padded_normal_step F (8::R) 1 0 0 6 8 1 4
        hFState (by intro hz; cases hz) (by decide) (by decide)
    have hCases5 : (f=11 ∧ w=1) ∨ (f=16 ∧ w=0) := by omega
    rcases hCases5 with ⟨hf11,hwOne⟩ | ⟨hf16,hwZero⟩
    · have hEleven2 : Terminal16State (11::(H++[10])) 7 := by
        simpa only [hShape5,hf11,List.cons_append] using hFTerminal
      have hHTerminal : Terminal16State (H++[10]) 4 :=
        terminal16_normal_step (H++[10]) 7 11 hEleven2 (by decide) (by decide)
      have hHState : AlignedPaddedState H (8::R) 1 0 0 4 8 1 := by
        simpa only [hwOne] using hAfter5
      obtain ⟨z,W,zr,k6,hShape6,_,hzr,hk6,hCell6,hAfter6⟩ :=
        aligned_padded_normal_step H R 1 0 0 4 8 1 4
          hHState hR (by decide) (by decide)
      have hz14 : z≤14 := by
        have hBound := (terminal16_head_bounds (H++[10]) 4 hHTerminal).2
        simpa only [hShape6,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      have hz11 : z=11 := by omega
      have hzrOne : zr=1 := by omega
      have hEleven3 : Terminal16State (11::(W++[10])) 4 := by
        simpa only [hShape6,hz11,List.cons_append] using hHTerminal
      have hWTerminal : Terminal16State (W++[10]) 7 :=
        terminal16_normal_step (W++[10]) 4 11 hEleven3 (by decide) (by decide)
      have hWr : exitCarry W.reverse 0=1 := by
        simpa only [hzrOne] using hAfter6.source_reverse
      have hWord : X=13::12::11::12::11::11::W := by
        rw [hShape,hx13,hShape2,ha12,hShape3,hd11,hShape4,he12,
          hShape5,hf11,hShape6,hz11]
      let G := N152CarrySeparation.NeutralRunInverse.aligned W 1 0
      have hG : bounded G := hAfter6.image_bounded
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 0 0=7::6::4::6::4::4::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hWr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hScan :
          15::13::10::10::10::8::paddedScan G 0 0 (4+exitCarry G.reverse 0) 8=
            15::13::10::10::10::8::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hCut1 := (List.cons.inj hScan).2
      have hCut2 := (List.cons.inj hCut1).2
      have hCut3 := (List.cons.inj hCut2).2
      have hCut4 := (List.cons.inj hCut3).2
      have hCut5 := (List.cons.inj hCut4).2
      have hCut6 := (List.cons.inj hCut5).2
      exact ⟨W,hWord,hAfter6.source_bounded,hG,hWr,hWTerminal,hCut6⟩
    · have hSixteen : Terminal16State (16::(H++[10])) 7 := by
        simpa only [hShape5,hf16,List.cons_append] using hFTerminal
      have hHTerminal : Terminal16State (H++[10]) 9 :=
        terminal16_normal_step (H++[10]) 7 16 hSixteen (by decide) (by decide)
      have hHState : AlignedPaddedState H (8::R) 1 0 0 4 8 0 := by
        simpa only [hwZero] using hAfter5
      exact False.elim (terminal_nine_eight_impossible H R hR hHTerminal hHState)
  · have hMarked : Terminal16State (16::(E++[10])) 6 := by
      simpa only [hShape3,hd16,List.cons_append] using hDTerminal
    have hEState : AlignedPaddedState E (10::10::8::R) 1 0 0 4 8 0 := by
      simpa only [huZero] using hAfter3
    exact False.elim
      (sixteen_excess_ten_ten_eight_impossible E R hR hMarked hEState)

#print axioms terminal_nine_eight_impossible
#print axioms sixteen_excess_ten_ten_eight_impossible
#print axioms phase8_raw_three_first_six
end B537PhaseEightRawThreeFirstSix
end UniformCapLeftTailDynamics
