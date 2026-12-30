import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase4 source cut for the remaining second3 target8,14,15.
The source terminal state has no appended suffix. Both source ports
and complete remaining scans are retained.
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
namespace B537PhaseFourEightFourteenFifteen

def EightFourteenFifteenResidual (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧ bounded (aligned A 0 1) ∧
    ((X=8::8::4::A ∧ exitCarry A.reverse 1=0 ∧ Terminal16State A 1 ∧
      AlignedPaddedState A R 0 1 1 8 4 0 ∧
      paddedScan (aligned A 0 1) 0 1
        (8+exitCarry (aligned A 0 1).reverse 1) 4=R) ∨
     (X=8::8::8::A ∧ exitCarry A.reverse 1=1 ∧ Terminal16State A 5 ∧
      AlignedPaddedState A R 0 1 1 8 4 1 ∧
      paddedScan (aligned A 0 1) 1 1
        (7+exitCarry (aligned A 0 1).reverse 1) 4=R))

theorem phase4_eight_fourteen_fifteen_complete_cut
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State X 3)
    (hMap : paddedScan (aligned X 0 1) 1 1
      (exitCarry (aligned X 0 1).reverse 1) 4=8::14::15::R) :
    EightFourteenFifteenResidual X R := by
  have hStart : AlignedPaddedState X (8::14::15::R) 0 1 1 1 4 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry (aligned X 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (14::15::R) 0 1 1 1 4 0 7
      hStart (by simp) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hx3,hs1⟩|⟨hx8,hs0⟩
  · have hThree : Terminal16State (3::A) 3 := by
      simpa only [hShape,hx3] using hTerminal
    have hAState : Terminal16State A 0 :=
      terminal16_normal_step A 3 3 hThree (by decide) (by decide)
    have hAFrame : AlignedPaddedState A (14::15::R) 0 1 1 7 4 1 := by
      simpa only [hs1] using hAfter
    obtain ⟨a,D,t,k2,hAWord,ha,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (15::R) 0 1 1 7 4 1 7
        hAFrame (by simp) (by decide) (by decide)
    have ha10 : a≤10 := by
      have hh := (terminal16_head_bounds A 0 hAState).2
      simpa only [hAWord,List.headD_cons,Nat.reduceAdd] using hh
    omega
  · have hEight : Terminal16State (8::A) 3 := by
      simpa only [hShape,hx8] using hTerminal
    have hAState : Terminal16State A 5 :=
      terminal16_normal_step A 3 8 hEight (by decide) (by decide)
    have hAFrame : AlignedPaddedState A (14::15::R) 0 1 1 7 4 0 := by
      simpa only [hs0] using hAfter
    obtain ⟨a,D,t,k2,hAWord,ha,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (15::R) 0 1 1 7 4 0 7
        hAFrame (by simp) (by decide) (by decide)
    have hLower : 5≤a+1 := by
      have hh := (terminal16_head_bounds A 5 hAState).1
      simpa only [hAWord,List.headD_cons] using hh
    have ha8 : a=8 := by omega
    have ht0 : t=0 := by omega
    have hEightA : Terminal16State (8::D) 5 := by
      simpa only [hAWord,ha8] using hAState
    have hDState : Terminal16State D 3 :=
      terminal16_normal_step D 5 8 hEightA (by decide) (by decide)
    have hDFrame : AlignedPaddedState D (15::R) 0 1 1 7 4 0 := by
      simpa only [ht0] using hAfter2
    obtain ⟨c,C,v,k3,hDWord,hc,hv,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step D R 0 1 1 7 4 0 8
        hDFrame hR (by decide) (by decide)
    have hThird : (c=4 ∧ v=0) ∨ (c=8 ∧ v=1) := by omega
    let G := aligned C 0 1
    have hG : bounded G := hAfter3.image_bounded
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    refine ⟨C,hAfter3.source_bounded,hG,?_⟩
    rcases hThird with ⟨hc4,hv0⟩|⟨hc8,hv1⟩
    · have hCr : exitCarry C.reverse 1=0 := by
        simpa only [hv0] using hAfter3.source_reverse
      have hFour : Terminal16State (4::C) 3 := by
        simpa only [hDWord,hc4] using hDState
      have hCState : Terminal16State C 1 :=
        terminal16_normal_step C 3 4 hFour (by decide) (by decide)
      have hWord : X=8::8::4::C := by
        rw [hShape,hx8,hAWord,ha8,hDWord,hc4]
      have hAlign : aligned X 0 1=16::16::8::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull : 8::14::15::paddedScan G 0 1
          (8+exitCarry G.reverse 1) 4=8::14::15::R := by
        rcases hPort with hPort|hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact Or.inl ⟨hWord,hCr,hCState,
        by simpa only [hv0] using hAfter3,
        (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2⟩
    · have hCr : exitCarry C.reverse 1=1 := by
        simpa only [hv1] using hAfter3.source_reverse
      have hEightD : Terminal16State (8::C) 3 := by
        simpa only [hDWord,hc8] using hDState
      have hCState : Terminal16State C 5 :=
        terminal16_normal_step C 3 8 hEightD (by decide) (by decide)
      have hWord : X=8::8::8::C := by
        rw [hShape,hx8,hAWord,ha8,hDWord,hc8]
      have hAlign : aligned X 0 1=16::16::17::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hCr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hFull : 8::14::15::paddedScan G 1 1
          (7+exitCarry G.reverse 1) 4=8::14::15::R := by
        rcases hPort with hPort|hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact Or.inr ⟨hWord,hCr,hCState,
        by simpa only [hv1] using hAfter3,
        (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2⟩

#print axioms phase4_eight_fourteen_fifteen_complete_cut
end B537PhaseFourEightFourteenFifteen
end UniformCapLeftTailDynamics
