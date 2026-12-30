import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Phase2 source prefix for the same actual target12,12,10.
The source's short literal10 and the complete target suffix remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
open B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoTwelveTwelveTenCut

theorem phase2_twelve_twelve_ten_complete_cut
    (X Z : List Nat) (hZ : Z≠[])
    (hX : bounded X) (hImage : bounded (aligned X 1 0))
    (hHead : X.headD 0=13)
    (hState : Terminal16State (X++[10]) 4)
    (hSource : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry (aligned X 1 0).reverse 0=0)
    (hExact : paddedScan (aligned X 1 0) 0 0 4 8=12::12::10::Z) :
    ∃ C, X=13::16::7::C ∧ Terminal16State (C++[10]) 0 ∧
      AlignedPaddedState C Z 0 0 0 6 8 0 ∧
      paddedScan (aligned C 0 0) 1 0
        (5+exitCarry (aligned C 0 0).reverse 0) 8=Z := by
  have hMap : AlignedPaddedState X (12::12::10::Z) 1 0 0 4 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hSource
      source_reverse_bit := by decide
      scan := ⟨0,4,by decide,by omega,hExact⟩ }
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (12::10::Z) 1 0 0 4 8 1 8
      hMap (by simp) (by decide) (by decide)
  have hX13 : x=13 := by
    simpa only [hWord,List.headD_cons] using hHead
  have hS : s=1 := by omega
  have hAState : Terminal16State (A++[10]) 9 :=
    terminal16_normal_step (A++[10]) 4 13
      (by simpa only [hWord,hX13,List.cons_append] using hState)
      (by decide) (by decide)
  have hAMap : AlignedPaddedState A (12::10::Z) 1 0 0 8 8 1 := by
    simpa only [hS] using hAfter
  obtain ⟨y,B,t,j,hAWord,hy,ht,hj,hACell,hNext⟩ :=
    aligned_padded_normal_step A (10::Z) 1 0 0 8 8 1 4
      hAMap (by simp) (by decide) (by decide)
  have hCases : (y=11 ∧ t=1) ∨ (y=16 ∧ t=0) := by omega
  rcases hCases with ⟨hY,hT⟩ | ⟨hY,hT⟩
  · have hBState : Terminal16State (B++[10]) 2 :=
      terminal16_normal_step (B++[10]) 9 11
        (by simpa only [hAWord,hY,List.cons_append] using hAState)
        (by decide) (by decide)
    have hBMap : AlignedPaddedState B (10::Z) 1 0 0 4 8 1 := by
      simpa only [hT] using hNext
    obtain ⟨z,C,r,l,hBWord,hz,hr,hl,hBCell,hLast⟩ :=
      aligned_padded_normal_step B Z 1 0 0 4 8 1 6
        hBMap hZ (by decide) (by decide)
    have hUpper : z≤12 := by
      have hh := (terminal16_head_bounds (B++[10]) 2 hBState).2
      simpa only [hBWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hZ12 : z=12 := by omega
    have hR : r=1 := by omega
    have hC : bounded C := hLast.source_bounded
    have hZero : exitCarry C.reverse 0=1 := by
      simpa only [hR] using hLast.source_reverse
    have hMono := phase8_exit_mono C.reverse 0 1 (by decide)
    have hOneBit : exitCarry C.reverse 1≤1 :=
      exit_bound C.reverse 1 (by decide)
        (fun a ha => hC a (List.mem_reverse.mp ha))
    have hOne : exitCarry C.reverse 1=1 := by omega
    have hTailBound : bounded (C++[10]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hC a ha
      · have heq : a=10 := List.mem_singleton.mp ha
        subst a
        decide
    have hTailReverse : exitCarry (C++[10]).reverse 1=1 := by
      simpa only [terminal_ten_reverse_one] using hOne
    have hExcess : Terminal16State (12::(C++[10])) 2 := by
      simpa only [hBWord,hZ12,List.cons_append] using hBState
    exact False.elim (terminal16_excess_reverse_impossible
      (C++[10]) 2 hExcess hTailBound hTailReverse)
  · have hBState : Terminal16State (B++[10]) 7 :=
      terminal16_normal_step (B++[10]) 9 16
        (by simpa only [hAWord,hY,List.cons_append] using hAState)
        (by decide) (by decide)
    have hBMap : AlignedPaddedState B (10::Z) 1 0 0 4 8 0 := by
      simpa only [hT] using hNext
    obtain ⟨z,C,r,l,hBWord,hz,hr,hl,hBCell,hLast⟩ :=
      aligned_padded_normal_step B Z 1 0 0 4 8 0 6
        hBMap hZ (by decide) (by decide)
    have hLower : 7≤z+1 := by
      have hh := (terminal16_head_bounds (B++[10]) 7 hBState).1
      simpa only [hBWord,List.cons_append,List.headD_cons] using hh
    have hZ7 : z=7 := by omega
    have hR : r=0 := by omega
    have hCState : Terminal16State (C++[10]) 0 :=
      terminal16_normal_step (C++[10]) 7 7
        (by simpa only [hBWord,hZ7,List.cons_append] using hBState)
        (by decide) (by decide)
    have hCMap : AlignedPaddedState C Z 0 0 0 6 8 0 := by
      simpa only [hR] using hLast
    have hCReverse : exitCarry C.reverse 0=0 := hCMap.source_reverse
    have hXWord : X=13::16::7::C := by
      simpa only [hX13,hAWord,hY,hBWord,hZ7] using hWord
    have hAligned : aligned X 1 0=8::13::15::aligned C 0 0 := by
      simp only [hXWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hCReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry (aligned C 0 0).reverse 0≤1 :=
      exit_bound _ 0 (by decide)
        (fun a ha => hCMap.image_bounded a (List.mem_reverse.mp ha))
    have hBits : exitCarry (aligned C 0 0).reverse 0=0 ∨
        exitCarry (aligned C 0 0).reverse 0=1 := by omega
    have hCExact : paddedScan (aligned C 0 0) 1 0
        (5+exitCarry (aligned C 0 0).reverse 0) 8=Z := by
      have hh := congrArg (fun L : List Nat => L.drop 3) hExact
      rcases hBits with hI | hI
      all_goals
        simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
          List.drop_succ_cons,List.drop_zero] using hh
    exact ⟨C,hXWord,hCState,hCMap,hCExact⟩

#print axioms phase2_twelve_twelve_ten_complete_cut
end B581PhaseTwoTwelveTwelveTenCut
end UniformCapLeftTailDynamics
