import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The forced Q3 prefix[10,12,8,5] restricts the SAME phase1 word.
The actual image reverse0=0 fixes the phase2 pad4. The stronger
short literal[10] source terminal state is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B537PhaseTwoTenTwelveEightFive

def PhaseTwoFourCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
    exitCarry A 1=0 ∧
    ((X=12::12::10::11::A ∧ exitCarry A.reverse 0=0 ∧
        Terminal16State (A++[10]) 5 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
          (3+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R) ∨
      (X=12::12::10::15::A ∧ exitCarry A.reverse 0=1 ∧
        Terminal16State (A++[10]) 9 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 1 0
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R))

theorem phase2_ten_twelve_eight_five_four
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hForward : exitCarry X 1=0)
    (hReverse : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 4 8=
      10::12::8::5::R) :
    PhaseTwoFourCases X R := by
  have hStart : AlignedPaddedState X (10::12::8::5::R) 1 0 0 4 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,4,by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (12::8::5::R) 1 0 0 4 8 1 6
      hStart (by intro he; cases he) (by decide) (by decide)
  have hx14 : x≤14 := by
    have hBound := (terminal16_head_bounds (X++[10]) 4 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hx12 : x=12 := by omega
  have hsOne : s=1 := by omega
  have hTwelve : Terminal16State (12::(A++[10])) 4 := by
    simpa only [hShape,hx12,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10]) 8 :=
    terminal16_normal_step (A++[10]) 4 12 hTwelve (by decide) (by decide)
  have hAState : AlignedPaddedState A (12::8::5::R) 1 0 0 6 8 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (8::5::R) 1 0 0 6 8 1 6
      hAState (by intro he; cases he) (by decide) (by decide)
  have hCases2 : (a=12 ∧ t=1) ∨ (a=17 ∧ t=0) := by omega
  rcases hCases2 with ⟨ha12,htOne⟩ | ⟨ha17,htZero⟩
  · have hTwelve2 : Terminal16State (12::(D++[10])) 8 := by
      simpa only [hShape2,ha12,List.cons_append] using hATerminal
    have hDTerminal : Terminal16State (D++[10]) 4 :=
      terminal16_normal_step (D++[10]) 8 12 hTwelve2 (by decide) (by decide)
    have hDState : AlignedPaddedState D (8::5::R) 1 0 0 6 8 1 := by
      simpa only [htOne] using hAfter2
    obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step D (5::R) 1 0 0 6 8 1 2
        hDState (by intro he; cases he) (by decide) (by decide)
    have hc14 : c≤14 := by
      have hBound := (terminal16_head_bounds (D++[10]) 4 hDTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    have hc10 : c=10 := by omega
    have huOne : u=1 := by omega
    have hTen : Terminal16State (10::(E++[10])) 4 := by
      simpa only [hShape3,hc10,List.cons_append] using hDTerminal
    have hETerminal : Terminal16State (E++[10]) 6 :=
      terminal16_normal_step (E++[10]) 4 10 hTen (by decide) (by decide)
    have hEState : AlignedPaddedState E (5::R) 1 0 0 2 8 1 := by
      simpa only [huOne] using hAfter3
    obtain ⟨e,H,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E R 1 0 0 2 8 1 3 hEState hR
        (by decide) (by decide)
    have hCases4 : (e=11 ∧ v=0) ∨ (e=15 ∧ v=1) := by omega
    let G := N152CarrySeparation.NeutralRunInverse.aligned H 1 0
    have hG : bounded G := hAfter4.image_bounded
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    rcases hCases4 with ⟨he11,hvZero⟩ | ⟨he15,hvOne⟩
    · have hEleven : Terminal16State (11::(H++[10])) 6 := by
        simpa only [hShape4,he11,List.cons_append] using hETerminal
      have hHTerminal : Terminal16State (H++[10]) 5 :=
        terminal16_normal_step (H++[10]) 6 11 hEleven (by decide) (by decide)
      have hHr : exitCarry H.reverse 0=0 := by
        simpa only [hvZero] using hAfter4.source_reverse
      have hWord : X=12::12::10::11::H := by
        rw [hShape,hx12,hShape2,ha12,hShape3,hc10,hShape4,he11]
      have hHForward : exitCarry H 1=0 := by
        simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 0=6::6::2::3::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hHr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull :
          10::12::8::5::paddedScan G 0 0 (3+exitCarry G.reverse 0) 8=
            10::12::8::5::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hCut1 := (List.cons.inj hFull).2
      have hCut2 := (List.cons.inj hCut1).2
      have hCut3 := (List.cons.inj hCut2).2
      have hCut4 := (List.cons.inj hCut3).2
      exact ⟨H,hAfter4.source_bounded,hG,hHForward,
        Or.inl ⟨hWord,hHr,hHTerminal,hCut4⟩⟩
    · have hFifteen : Terminal16State (15::(H++[10])) 6 := by
        simpa only [hShape4,he15,List.cons_append] using hETerminal
      have hHTerminal : Terminal16State (H++[10]) 9 :=
        terminal16_normal_step (H++[10]) 6 15 hFifteen (by decide) (by decide)
      have hHr : exitCarry H.reverse 0=1 := by
        simpa only [hvOne] using hAfter4.source_reverse
      have hWord : X=12::12::10::15::H := by
        rw [hShape,hx12,hShape2,ha12,hShape3,hc10,hShape4,he15]
      have hHForward : exitCarry H 1=0 := by
        simpa only [hWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hForward
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 0=6::6::2::12::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hHr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull :
          10::12::8::5::paddedScan G 1 0 (2+exitCarry G.reverse 0) 8=
            10::12::8::5::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hCut1 := (List.cons.inj hFull).2
      have hCut2 := (List.cons.inj hCut1).2
      have hCut3 := (List.cons.inj hCut2).2
      have hCut4 := (List.cons.inj hCut3).2
      exact ⟨H,hAfter4.source_bounded,hG,hHForward,
        Or.inr ⟨hWord,hHr,hHTerminal,hCut4⟩⟩
  · have hSeventeen : Terminal16State (17::(D++[10])) 8 := by
      simpa only [hShape2,ha17,List.cons_append] using hATerminal
    have hDTerminal : Terminal16State (D++[10]) 9 :=
      terminal16_normal_step (D++[10]) 8 17 hSeventeen (by decide) (by decide)
    have hDState : AlignedPaddedState D (8::5::R) 1 0 0 6 8 0 := by
      simpa only [htZero] using hAfter2
    obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,_⟩ :=
      aligned_padded_normal_step D (5::R) 1 0 0 6 8 0 2
        hDState (by intro he; cases he) (by decide) (by decide)
    have hLower : 9≤c+1 := by
      have hBound := (terminal16_head_bounds (D++[10]) 9 hDTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hBound
    omega

#print axioms phase2_ten_twelve_eight_five_four
end B537PhaseTwoTenTwelveEightFive
end UniformCapLeftTailDynamics
