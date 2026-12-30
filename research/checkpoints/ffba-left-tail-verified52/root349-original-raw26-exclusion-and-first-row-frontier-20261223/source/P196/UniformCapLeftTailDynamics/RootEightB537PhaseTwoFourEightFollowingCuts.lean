import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete following-cell cuts for the state4 and state8 arms of
the phase2 target8,8 residual. The target4/8 choice and literal [10]
source border are retained in every full remaining scan.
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
namespace B537PhaseTwoFourEightFollowingCuts

def PhaseTwoStateFourFollowingCases (X R : List Nat) (d : Nat) : Prop :=
  ∃ A, bounded A ∧ bounded (aligned A 0 0) ∧ exitCarry A.reverse 0=1 ∧
    ((d=4 ∧ X=4::A ∧ Terminal16State (A++[10]) 0 ∧
      AlignedPaddedState A R 0 0 0 1 8 1 ∧
      paddedScan (aligned A 0 0) 1 0
        (exitCarry (aligned A 0 0).reverse 0) 8=R) ∨
     (d=8 ∧ X=6::A ∧ Terminal16State (A++[10]) 2 ∧
      AlignedPaddedState A R 0 0 0 5 8 1 ∧
      paddedScan (aligned A 0 0) 1 0
        (4+exitCarry (aligned A 0 0).reverse 0) 8=R))

def PhaseTwoStateEightFollowingCases (X R : List Nat) (d : Nat) : Prop :=
  ∃ A, bounded A ∧ bounded (aligned A 1 0) ∧
    ((d=4 ∧ X=10::A ∧ exitCarry A.reverse 0=0 ∧
      Terminal16State (A++[10]) 2 ∧
      AlignedPaddedState A R 1 0 0 1 8 0 ∧
      paddedScan (aligned A 1 0) 0 0
        (1+exitCarry (aligned A 1 0).reverse 0) 8=R) ∨
     (d=4 ∧ X=14::A ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 6 ∧
      AlignedPaddedState A R 1 0 0 1 8 1 ∧
      paddedScan (aligned A 1 0) 1 0
        (exitCarry (aligned A 1 0).reverse 0) 8=R) ∨
     (d=8 ∧ X=12::A ∧ exitCarry A.reverse 0=0 ∧
      Terminal16State (A++[10]) 4 ∧
      AlignedPaddedState A R 1 0 0 5 8 0 ∧
      paddedScan (aligned A 1 0) 0 0
        (5+exitCarry (aligned A 1 0).reverse 0) 8=R) ∨
     (d=8 ∧ X=16::A ∧ exitCarry A.reverse 0=1 ∧
      Terminal16State (A++[10]) 8 ∧
      AlignedPaddedState A R 1 0 0 5 8 1 ∧
      paddedScan (aligned A 1 0) 1 0
        (4+exitCarry (aligned A 1 0).reverse 0) 8=R))

theorem phase2_state_four_following_four_eight_complete_cut
    (X R : List Nat) (d : Nat) (hd : d=4 ∨ d=8) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 4)
    (hMap : paddedScan (aligned X 1 0) 0 0
      (3+exitCarry (aligned X 1 0).reverse 0) 8=d::R) :
    PhaseTwoStateFourFollowingCases X R d := by
  have hStart : AlignedPaddedState X (d::R) 1 0 0 3 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,3+exitCarry (aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  have hSum : 3+(d-3)=d := by omega
  have hLo : 1≤d-3 := by omega
  have hHi : d-3≤8 := by omega
  obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X R 1 0 0 3 8 0 (d-3)
      (by simpa only [hSum] using hStart) hR hLo hHi
  have hLower : 4≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10]) 4 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have hCases : (d=4 ∧ x=4) ∨ (d=8 ∧ x=6) := by omega
  have hs1 : s=1 := by omega
  have hAr : exitCarry A.reverse 0=1 := by
    simpa only [hs1] using hAfter.source_reverse
  let G := aligned A 0 0
  have hG : bounded G := hAfter.image_bounded
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
  refine ⟨A,hAfter.source_bounded,hG,hAr,?_⟩
  rcases hCases with ⟨hd4,hx4⟩|⟨hd8,hx6⟩
  · have hFour : Terminal16State (4::(A++[10])) 4 := by
      simpa only [hShape,hx4,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 0 :=
      terminal16_normal_step (A++[10]) 4 4 hFour (by decide) (by decide)
    have hWord : X=4::A := by simpa only [hx4] using hShape
    have hAlign : aligned X 1 0=10::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 4::paddedScan G 1 0 (exitCarry G.reverse 0) 8=4::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd4,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inl ⟨hd4,hWord,hAState,
      by simpa only [hd4,hs1] using hAfter,(List.cons.inj hFull).2⟩
  · have hSix : Terminal16State (6::(A++[10])) 4 := by
      simpa only [hShape,hx6,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 4 6 hSix (by decide) (by decide)
    have hWord : X=6::A := by simpa only [hx6] using hShape
    have hAlign : aligned X 1 0=14::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 8::paddedScan G 1 0
        (4+exitCarry G.reverse 0) 8=8::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd8,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inr ⟨hd8,hWord,hAState,
      by simpa only [hd8,hs1] using hAfter,(List.cons.inj hFull).2⟩

theorem phase2_state_eight_following_four_eight_complete_cut
    (X R : List Nat) (d : Nat) (hd : d=4 ∨ d=8) (hR : R≠[])
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 8)
    (hMap : paddedScan (aligned X 1 0) 1 0
      (2+exitCarry (aligned X 1 0).reverse 0) 8=d::R) :
    PhaseTwoStateEightFollowingCases X R d := by
  have hStart : AlignedPaddedState X (d::R) 1 0 0 3 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry (aligned X 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  have hSum : 3+(d-3)=d := by omega
  have hLo : 1≤d-3 := by omega
  have hHi : d-3≤8 := by omega
  obtain ⟨x,A,s,k,hShape,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X R 1 0 0 3 8 1 (d-3)
      (by simpa only [hSum] using hStart) hR hLo hHi
  have hCases :
      (d=4 ∧ x=10 ∧ s=0) ∨ (d=4 ∧ x=14 ∧ s=1) ∨
      (d=8 ∧ x=12 ∧ s=0) ∨ (d=8 ∧ x=16 ∧ s=1) := by omega
  let G := aligned A 1 0
  have hG : bounded G := hAfter.image_bounded
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
  refine ⟨A,hAfter.source_bounded,hG,?_⟩
  rcases hCases with ⟨hd4,hx10,hs0⟩|⟨hd4,hx14,hs1⟩|
    ⟨hd8,hx12,hs0⟩|⟨hd8,hx16,hs1⟩
  · have hAr : exitCarry A.reverse 0=0 := by
      simpa only [hs0] using hAfter.source_reverse
    have hTen : Terminal16State (10::(A++[10])) 8 := by
      simpa only [hShape,hx10,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 8 10 hTen (by decide) (by decide)
    have hWord : X=10::A := by simpa only [hx10] using hShape
    have hAlign : aligned X 1 0=1::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 4::paddedScan G 0 0
        (1+exitCarry G.reverse 0) 8=4::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd4,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inl ⟨hd4,hWord,hAr,hAState,
      by simpa only [hd4,hs0] using hAfter,(List.cons.inj hFull).2⟩
  · have hAr : exitCarry A.reverse 0=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hFourteen : Terminal16State (14::(A++[10])) 8 := by
      simpa only [hShape,hx14,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 6 :=
      terminal16_normal_step (A++[10]) 8 14 hFourteen (by decide) (by decide)
    have hWord : X=14::A := by simpa only [hx14] using hShape
    have hAlign : aligned X 1 0=10::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 4::paddedScan G 1 0 (exitCarry G.reverse 0) 8=4::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd4,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inr (Or.inl ⟨hd4,hWord,hAr,hAState,
      by simpa only [hd4,hs1] using hAfter,(List.cons.inj hFull).2⟩)
  · have hAr : exitCarry A.reverse 0=0 := by
      simpa only [hs0] using hAfter.source_reverse
    have hTwelve : Terminal16State (12::(A++[10])) 8 := by
      simpa only [hShape,hx12,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 4 :=
      terminal16_normal_step (A++[10]) 8 12 hTwelve (by decide) (by decide)
    have hWord : X=12::A := by simpa only [hx12] using hShape
    have hAlign : aligned X 1 0=5::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 8::paddedScan G 0 0
        (5+exitCarry G.reverse 0) 8=8::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd8,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inr (Or.inr (Or.inl ⟨hd8,hWord,hAr,hAState,
      by simpa only [hd8,hs0] using hAfter,(List.cons.inj hFull).2⟩))
  · have hAr : exitCarry A.reverse 0=1 := by
      simpa only [hs1] using hAfter.source_reverse
    have hSixteen : Terminal16State (16::(A++[10])) 8 := by
      simpa only [hShape,hx16,List.cons_append] using hTerminal
    have hAState : Terminal16State (A++[10]) 8 :=
      terminal16_normal_step (A++[10]) 8 16 hSixteen (by decide) (by decide)
    have hWord : X=16::A := by simpa only [hx16] using hShape
    have hAlign : aligned X 1 0=14::G := by
      simp only [hWord,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hFull : 8::paddedScan G 1 0
        (4+exitCarry G.reverse 0) 8=8::R := by
      rcases hPort with hPort|hPort
      all_goals
        simpa only [hAlign,hd8,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact Or.inr (Or.inr (Or.inr ⟨hd8,hWord,hAr,hAState,
      by simpa only [hd8,hs1] using hAfter,(List.cons.inj hFull).2⟩))

#print axioms phase2_state_four_following_four_eight_complete_cut
#print axioms phase2_state_eight_following_four_eight_complete_cut
end B537PhaseTwoFourEightFollowingCuts
end UniformCapLeftTailDynamics
