import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete two-cell phase2 cut at state9 and target8,8.
All three source alternatives preserve the literal [10] border,
the original complete target suffix, and their own image carry.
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
namespace B537PhaseTwoStateNineEightEightCut

def PhaseTwoStateNineEightEightResidual (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    ((X=12::5::A ∧ bounded (aligned A 0 0) ∧
      exitCarry A.reverse 0=1 ∧ Terminal16State (A++[10]) 2 ∧
      AlignedPaddedState A R 0 0 0 3 8 1 ∧
      paddedScan (aligned A 0 0) 1 0
        (2+exitCarry (aligned A 0 0).reverse 0) 8=R) ∨
     (X=16::11::A ∧ bounded (aligned A 1 0) ∧
      exitCarry A.reverse 0=0 ∧ Terminal16State (A++[10]) 4 ∧
      AlignedPaddedState A R 1 0 0 3 8 0 ∧
      paddedScan (aligned A 1 0) 0 0
        (3+exitCarry (aligned A 1 0).reverse 0) 8=R) ∨
     (X=16::15::A ∧ bounded (aligned A 1 0) ∧
      exitCarry A.reverse 0=1 ∧ Terminal16State (A++[10]) 8 ∧
      AlignedPaddedState A R 1 0 0 3 8 1 ∧
      paddedScan (aligned A 1 0) 1 0
        (2+exitCarry (aligned A 1 0).reverse 0) 8=R))

theorem phase2_state_nine_target_eight_eight_complete_cut
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 9)
    (hMap : paddedScan (aligned X 1 0) 1 0
      (2+exitCarry (aligned X 1 0).reverse 0) 8=8::8::R) :
    PhaseTwoStateNineEightEightResidual X R := by
  have hStart : AlignedPaddedState X (8::8::R) 1 0 0 3 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (8::R) 1 0 0 3 8 1 5
      hStart (by simp) (by decide) (by decide)
  have hFirst : (x=12 ∧ s=0) ∨ (x=16 ∧ s=1) := by omega
  rcases hFirst with ⟨hx12,hs0⟩|⟨hx16,hs1⟩
  · have hTwelve : Terminal16State (12::(A++[10])) 9 := by
      simpa only [hShape,hx12,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 3 :=
      terminal16_normal_step (A++[10]) 9 12 hTwelve (by decide) (by decide)
    have hAFrame : AlignedPaddedState A (8::R) 1 0 0 5 8 0 := by
      simpa only [hs0] using hAfter
    obtain ⟨a,C,t,k2,hAWord,ha,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 1 0 0 5 8 0 3
        hAFrame hR (by decide) (by decide)
    have hLower : 3≤a+1 := by
      have hh := (terminal16_head_bounds (A++[10]) 3 hAState).1
      simpa only [hAWord,List.cons_append,List.headD_cons] using hh
    have ha5 : a=5 := by omega
    have ht1 : t=1 := by omega
    have hCr : exitCarry C.reverse 0=1 := by
      simpa only [ht1] using hAfter2.source_reverse
    have hFive : Terminal16State (5::(C++[10])) 3 := by
      simpa only [hAWord,ha5,List.cons_append] using hAState
    have hCState : Terminal16State (C++[10]) 2 :=
      terminal16_normal_step (C++[10]) 3 5 hFive (by decide) (by decide)
    let G := aligned C 0 0
    have hG : bounded G := hAfter2.image_bounded
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hWord : X=12::5::C := by
      rw [hShape,hx12,hAWord,ha5]
    have hAlign : aligned X 1 0=5::12::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 8::8::paddedScan G 1 0
        (2+exitCarry G.reverse 0) 8=8::8::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨C,hAfter2.source_bounded,Or.inl ⟨hWord,hG,hCr,hCState,
      by simpa only [ht1] using hAfter2,
      (List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hSixteen : Terminal16State (16::(A++[10])) 9 := by
      simpa only [hShape,hx16,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 7 :=
      terminal16_normal_step (A++[10]) 9 16 hSixteen (by decide) (by decide)
    have hAFrame : AlignedPaddedState A (8::R) 1 0 0 5 8 1 := by
      simpa only [hs1] using hAfter
    obtain ⟨a,C,t,k2,hAWord,ha,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 1 0 0 5 8 1 3
        hAFrame hR (by decide) (by decide)
    have hSecond : (a=11 ∧ t=0) ∨ (a=15 ∧ t=1) := by omega
    let G := aligned C 1 0
    have hG : bounded G := hAfter2.image_bounded
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    refine ⟨C,hAfter2.source_bounded,Or.inr ?_⟩
    rcases hSecond with ⟨ha11,ht0⟩|⟨ha15,ht1⟩
    · have hCr : exitCarry C.reverse 0=0 := by
        simpa only [ht0] using hAfter2.source_reverse
      have hEleven : Terminal16State (11::(C++[10])) 7 := by
        simpa only [hAWord,ha11,List.cons_append] using hAState
      have hCState : Terminal16State (C++[10]) 4 :=
        terminal16_normal_step (C++[10]) 7 11 hEleven (by decide) (by decide)
      have hWord : X=16::11::C := by
        rw [hShape,hx16,hAWord,ha11]
      have hAlign : aligned X 1 0=14::3::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull : 8::8::paddedScan G 0 0
          (3+exitCarry G.reverse 0) 8=8::8::R := by
        rcases hPort with hPort|hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact Or.inl ⟨hWord,hG,hCr,hCState,
        by simpa only [ht0] using hAfter2,
        (List.cons.inj (List.cons.inj hFull).2).2⟩
    · have hCr : exitCarry C.reverse 0=1 := by
        simpa only [ht1] using hAfter2.source_reverse
      have hFifteen : Terminal16State (15::(C++[10])) 7 := by
        simpa only [hAWord,ha15,List.cons_append] using hAState
      have hCState : Terminal16State (C++[10]) 8 :=
        terminal16_normal_step (C++[10]) 7 15 hFifteen (by decide) (by decide)
      have hWord : X=16::15::C := by
        rw [hShape,hx16,hAWord,ha15]
      have hAlign : aligned X 1 0=14::12::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull : 8::8::paddedScan G 1 0
          (2+exitCarry G.reverse 0) 8=8::8::R := by
        rcases hPort with hPort|hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact Or.inr ⟨hWord,hG,hCr,hCState,
        by simpa only [ht1] using hAfter2,
        (List.cons.inj (List.cons.inj hFull).2).2⟩

#print axioms phase2_state_nine_target_eight_eight_complete_cut
end B537PhaseTwoStateNineEightEightCut
end UniformCapLeftTailDynamics
