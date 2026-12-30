import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete SAME phase6 target8,9 cut at original terminal state8.
All three physical source pairs retain their exact suffix state,
source/image ports, frame and original two-cell scan continuation.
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
namespace B537PhaseSixStateEightTargetEightNine

def PhaseSixStateEightEightNineResidual (L R : List Nat) : Prop :=
  ∃ B, bounded B ∧
    ((L=12::6::B ∧ bounded (aligned B 0 1) ∧
      exitCarry B.reverse 1=0 ∧ Terminal16State (B++[10,13]) 2 ∧
      AlignedPaddedState B R 0 1 0 4 2 0 ∧
      paddedScan (aligned B 0 1) 1 0
        (3+exitCarry (aligned B 0 1).reverse 0) 2=R) ∨
     (L=16::11::B ∧ bounded (aligned B 1 1) ∧
      exitCarry B.reverse 1=1 ∧ Terminal16State (B++[10,13]) 3 ∧
      AlignedPaddedState B R 1 1 0 4 2 1 ∧
      paddedScan (aligned B 1 1) 0 0
        (4+exitCarry (aligned B 1 1).reverse 0) 2=R) ∨
     (L=16::16::B ∧ bounded (aligned B 1 1) ∧
      exitCarry B.reverse 1=0 ∧ Terminal16State (B++[10,13]) 8 ∧
      AlignedPaddedState B R 1 1 0 4 2 0 ∧
      paddedScan (aligned B 1 1) 1 0
        (3+exitCarry (aligned B 1 1).reverse 0) 2=R))

theorem phase6_state_eight_target_eight_nine_complete_cut
    (L R : List Nat) (hR : R≠[])
    (hL : bounded L) (hImage : bounded (aligned L 1 1))
    (hReverse : exitCarry L.reverse 1=1)
    (hTerminal : Terminal16State (L++[10,13]) 8)
    (hMap : paddedScan (aligned L 1 1) 1 0
      (2+exitCarry (aligned L 1 1).reverse 0) 2=8::9::R) :
    PhaseSixStateEightEightNineResidual L R := by
  have hStart : AlignedPaddedState L (8::9::R) 1 1 0 3 2 1 :=
    { source_bounded := hL
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned L 1 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hLWord,hx,hs,hk,hFirst,hAFrame⟩ :=
    aligned_padded_normal_step L (9::R) 1 1 0 3 2 1 5
      hStart (by simp) (by decide) (by decide)
  have hFirstCases : (x=12 ∧ s=0) ∨ (x=16 ∧ s=1) := by omega
  have hFirstState : Terminal16State (x::(A++[10,13])) 8 := by
    simpa only [hLWord,List.cons_append] using hTerminal
  have hAState : Terminal16State (A++[10,13]) (x-8) :=
    terminal16_normal_step (A++[10,13]) 8 x hFirstState
      (by omega) (by omega)
  obtain ⟨a,B,v,j,hAWord,ha,hv,hj,hSecond,hBFrame⟩ :=
    aligned_padded_normal_step A R 1 1 0 5 2 s 4
      hAFrame hR (by decide) (by decide)
  have hLower : x-8≤a+1 := by
    have hh := (terminal16_head_bounds (A++[10,13]) (x-8) hAState).1
    simpa only [hAWord,List.cons_append,List.headD_cons] using hh
  have hCases :
      (x=12 ∧ s=0 ∧ a=6 ∧ v=0) ∨
      (x=16 ∧ s=1 ∧ a=11 ∧ v=1) ∨
      (x=16 ∧ s=1 ∧ a=16 ∧ v=0) := by omega
  have hSecondState : Terminal16State (a::(B++[10,13])) (x-8) := by
    simpa only [hAWord,List.cons_append] using hAState
  have hBState : Terminal16State (B++[10,13]) (a-(x-8)) :=
    terminal16_normal_step (B++[10,13]) (x-8) a hSecondState
      (by omega) (by omega)
  rcases hCases with ⟨hx12,hs0,ha6,hv0⟩ |
    ⟨hx16,hs1,ha11,hv1⟩ | ⟨hx16,hs1,ha16,hv0⟩
  · subst x; subst s; subst a; subst v
    let G := aligned B 0 1
    have hG : bounded G := hBFrame.image_bounded
    have hAr : exitCarry A.reverse 1=0 := hAFrame.source_reverse
    have hBr : exitCarry B.reverse 1=0 := hBFrame.source_reverse
    have hAlignA : aligned A 1 1=13::G := by
      simp only [hAWord,aligned_cons,hBr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hAlignL : aligned L 1 1=5::13::G := by
      simp only [hLWord,aligned_cons,hAr,hAlignA,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hu : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hBits : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 8::9::paddedScan G 1 0
        (3+exitCarry G.reverse 0) 2=8::9::R := by
      rcases hBits with hBit|hBit
      all_goals
        simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hBit,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
          using hMap
    refine ⟨B,hBFrame.source_bounded,Or.inl ⟨?_,hG,hBr,hBState,hBFrame,?_⟩⟩
    · simpa only [hAWord] using hLWord
    · exact (List.cons.inj (List.cons.inj hFull).2).2
  · subst x; subst s; subst a; subst v
    let G := aligned B 1 1
    have hG : bounded G := hBFrame.image_bounded
    have hAr : exitCarry A.reverse 1=1 := hAFrame.source_reverse
    have hBr : exitCarry B.reverse 1=1 := hBFrame.source_reverse
    have hAlignA : aligned A 1 1=4::G := by
      simp only [hAWord,aligned_cons,hBr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hAlignL : aligned L 1 1=14::4::G := by
      simp only [hLWord,aligned_cons,hAr,hAlignA,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hu : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hBits : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 8::9::paddedScan G 0 0
        (4+exitCarry G.reverse 0) 2=8::9::R := by
      rcases hBits with hBit|hBit
      all_goals
        simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hBit,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
          using hMap
    refine ⟨B,hBFrame.source_bounded,Or.inr (Or.inl ⟨?_,hG,hBr,hBState,hBFrame,?_⟩)⟩
    · simpa only [hAWord] using hLWord
    · exact (List.cons.inj (List.cons.inj hFull).2).2
  · subst x; subst s; subst a; subst v
    let G := aligned B 1 1
    have hG : bounded G := hBFrame.image_bounded
    have hAr : exitCarry A.reverse 1=1 := hAFrame.source_reverse
    have hBr : exitCarry B.reverse 1=0 := hBFrame.source_reverse
    have hAlignA : aligned A 1 1=13::G := by
      simp only [hAWord,aligned_cons,hBr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hAlignL : aligned L 1 1=14::13::G := by
      simp only [hLWord,aligned_cons,hAr,hAlignA,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hu : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hBits : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 8::9::paddedScan G 1 0
        (3+exitCarry G.reverse 0) 2=8::9::R := by
      rcases hBits with hBit|hBit
      all_goals
        simpa only [hAlignL,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hBit,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
          using hMap
    refine ⟨B,hBFrame.source_bounded,Or.inr (Or.inr ⟨?_,hG,hBr,hBState,hBFrame,?_⟩)⟩
    · simpa only [hAWord] using hLWord
    · exact (List.cons.inj (List.cons.inj hFull).2).2

#print axioms phase6_state_eight_target_eight_nine_complete_cut
end B537PhaseSixStateEightTargetEightNine
end UniformCapLeftTailDynamics
