import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightThirteenFiveBoundary
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! The SAME actual phase8 parent excludes Q9 prefix
[15,13,10,12,13,5,10]. Every first-four alternative is retained;
the13/12 branch's exact outer inlet0 is essential.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
open B537PhaseEightThirteenFiveBoundary LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightThirteenFiveTen

theorem phase8_thirteen_five_ten_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      15::13::10::12::13::5::10::R) : False := by
  have hStart : AlignedPaddedState X (15::13::10::12::13::5::10::R) 0 0 0 8 8 1 :=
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
    aligned_padded_normal_step X (13::10::12::13::5::10::R) 0 0 0 8 8 1 7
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
  have hAState : AlignedPaddedState A (13::10::12::13::5::10::R) 1 0 0 7 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (10::12::13::5::10::R) 1 0 0 7 8 1 6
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
  have hDState : AlignedPaddedState D (10::12::13::5::10::R) 1 0 0 6 8 1 := by
    simpa only [htOne] using hAfter2
  obtain ⟨d,E,u,j,hShape3,_,hu,hj,hCell3,hAfter3⟩ :=
    aligned_padded_normal_step D (12::13::5::10::R) 1 0 0 6 8 1 4
      hDState (by intro hz; cases hz) (by decide) (by decide)
  have hCases3 : (d=11 ∧ u=1) ∨ (d=16 ∧ u=0) := by omega
  rcases hCases3 with ⟨hd11,huOne⟩ | ⟨hd16,huZero⟩
  · have hEleven : Terminal16State (11::(E++[10])) 6 := by
      simpa only [hShape3,hd11,List.cons_append] using hDTerminal
    have hETerminal : Terminal16State (E++[10]) 5 :=
      terminal16_normal_step (E++[10]) 6 11 hEleven (by decide) (by decide)
    have hEState : AlignedPaddedState E (12::13::5::10::R) 1 0 0 4 8 1 := by
      simpa only [huOne] using hAfter3
    obtain ⟨e,F,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E (13::5::10::R) 1 0 0 4 8 1 8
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
    have hFState : AlignedPaddedState F (13::5::10::R) 1 0 0 8 8 1 := by
      simpa only [hvOne] using hAfter4
    obtain ⟨f,H,w,k5,hShape5,_,hw,hk5,hCell5,hAfter5⟩ :=
      aligned_padded_normal_step F (5::10::R) 1 0 0 8 8 1 5
        hFState (by intro hz; cases hz) (by decide) (by decide)
    have hCases5 : (f=12 ∧ w=0) ∨ (f=16 ∧ w=1) := by omega
    rcases hCases5 with ⟨hf12,hwZero⟩ | ⟨hf16,hwOne⟩
    · have hHr : exitCarry H.reverse 0=0 := by
        simpa only [hwZero] using hAfter5.source_reverse
      let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0
      have hG : bounded G := hAfter5.image_bounded
      have hWord : X=13::12::11::13::12::H := by
        rw [hShape,hx13,hShape2,ha12,hShape3,hd11,hShape4,he13,hShape5,hf12]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 0 0=7::6::4::8::5::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hHr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hScan :
          15::13::10::12::13::paddedScan G 0 0 (5+exitCarry G.reverse 0) 8=
            15::13::10::12::13::5::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hCut1 := (List.cons.inj hScan).2
      have hCut2 := (List.cons.inj hCut1).2
      have hCut3 := (List.cons.inj hCut2).2
      have hCut4 := (List.cons.inj hCut3).2
      have hCut5 := (List.cons.inj hCut4).2
      exact low_one_zero_source_equal_head_impossible H (10::R) 0 0 5 8
        (by decide) (by decide) (by decide) hAfter5.source_bounded hG hHr hCut5
    · have hSixteen : Terminal16State (16::(H++[10])) 8 := by
        simpa only [hShape5,hf16,List.cons_append] using hFTerminal
      have hHTerminal : Terminal16State (H++[10]) 8 :=
        terminal16_normal_step (H++[10]) 8 16 hSixteen (by decide) (by decide)
      have hHState : AlignedPaddedState H (5::10::R) 1 0 0 5 8 1 := by
        simpa only [hwOne] using hAfter5
      exact terminal_eight_five_ten_impossible H R hHTerminal hHState
  · have hMarked : Terminal16State (16::(E++[10])) 6 := by
      simpa only [hShape3,hd16,List.cons_append] using hDTerminal
    have hEState : AlignedPaddedState E (12::13::5::10::R) 1 0 0 4 8 0 := by
      simpa only [huZero] using hAfter3
    obtain ⟨e,F,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E (13::5::10::R) 1 0 0 4 8 0 8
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
      have hFState : AlignedPaddedState F (13::5::10::R) 0 0 0 8 8 1 := by
        simpa only [hvOne] using hAfter4
      obtain ⟨f,H,w,k5,hShape5,_,hw,hk5,hCell5,hAfter5⟩ :=
        aligned_padded_normal_step F (5::10::R) 0 0 0 8 8 1 5
          hFState (by intro hz; cases hz) (by decide) (by decide)
      have hf14 : f≤14 := by
        have hBound := (terminal16_head_bounds (F++[10]) 4 hFFour).2
        simpa only [hShape5,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      have hf12 : f=12 := by omega
      have hwOne : w=1 := by omega
      have hTwelve2 : Terminal16State (12::(H++[10])) 4 := by
        simpa only [hShape5,hf12,List.cons_append] using hFFour
      have hHTerminal : Terminal16State (H++[10]) 8 :=
        terminal16_normal_step (H++[10]) 4 12 hTwelve2 (by decide) (by decide)
      have hHState : AlignedPaddedState H (5::10::R) 1 0 0 5 8 1 := by
        simpa only [hwOne] using hAfter5
      exact terminal_eight_five_ten_impossible H R hHTerminal hHState
    · have hFNine : Terminal16State (F++[10]) 9 := by
        simpa only [he8,Nat.reduceAdd] using hFTerminal
      have hFState : AlignedPaddedState F (13::5::10::R) 0 0 0 8 8 0 := by
        simpa only [hvZero] using hAfter4
      obtain ⟨f,H,w,k5,hShape5,_,hw,hk5,hCell5,_⟩ :=
        aligned_padded_normal_step F (5::10::R) 0 0 0 8 8 0 5
          hFState (by intro hz; cases hz) (by decide) (by decide)
      have hLower : 9≤f+1 := by
        have hBound := (terminal16_head_bounds (F++[10]) 9 hFNine).1
        simpa only [hShape5,List.cons_append,List.headD_cons] using hBound
      omega

#print axioms phase8_thirteen_five_ten_impossible
end B537PhaseEightThirteenFiveTen
end UniformCapLeftTailDynamics
