import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Q5 head7 tail against the complete phase6 target11,10.
The excess16 alternative is rejected with its original reverse1 carry.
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
namespace B581PhaseSixSevenTail

theorem phase6_terminal_six_eleven_ten
    (C Z : List Nat)
    (hState : Terminal16State (C++[10,13]) 6)
    (hMap : AlignedPaddedState C (11::10::7::Z) 0 1 0 7 2 1)
    (hScan : paddedScan (aligned C 0 1) 1 0
      (6+exitCarry (aligned C 0 1).reverse 0) 2=11::10::7::Z) :
    ∃ X, C=12::7::X ∧ Terminal16State (X++[10,13]) 1 ∧
      AlignedPaddedState X (7::Z) 0 1 0 6 2 0 ∧
      paddedScan (aligned X 0 1) 1 0
        (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z := by
  obtain ⟨x,D,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step C (10::7::Z) 0 1 0 7 2 1 4
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=12 ∧ s=0) ∨ (x=16 ∧ s=1) := by omega
  have hTwelve : x=12 ∧ s=0 := by
    rcases hCases with hGood | ⟨hSixteen,hOne⟩
    · exact hGood
    · have hDReverse : exitCarry D.reverse 1=1 := by
        simpa only [hOne] using hAfter.source_reverse
      have hPadded : bounded (D++[10,13]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hAfter.source_bounded a ha
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with rfl | rfl <;> decide
      have hPaddedReverse : exitCarry (D++[10,13]).reverse 1=1 := by
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,hDReverse]
      have hExcess : Terminal16State (16::(D++[10,13])) 6 := by
        simpa only [hWord,hSixteen,List.cons_append] using hState
      exact False.elim (terminal16_excess_reverse_impossible
        (D++[10,13]) 6 hExcess hPadded hPaddedReverse)
  obtain ⟨hX,hS⟩ := hTwelve
  have hDState : Terminal16State (D++[10,13]) 6 :=
    terminal16_normal_step (D++[10,13]) 6 12
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hDMap : AlignedPaddedState D (10::7::Z) 1 1 0 4 2 0 := by
    simpa only [hS] using hAfter
  obtain ⟨y,X,t,j,hDword,hy,ht,hj,hDcell,hNext⟩ :=
    aligned_padded_normal_step D (7::Z) 1 1 0 4 2 0 6
      hDMap (by simp) (by decide) (by decide)
  have hLower : 6≤y+1 := by
    have h := (terminal16_head_bounds (D++[10,13]) 6 hDState).1
    simpa only [hDword,List.cons_append,List.headD_cons] using h
  have hY : y=7 := by omega
  have hT : t=0 := by omega
  have hXState : Terminal16State (X++[10,13]) 1 :=
    terminal16_normal_step (X++[10,13]) 6 7
      (by simpa only [hDword,hY,List.cons_append] using hDState)
      (by decide) (by decide)
  have hXMap : AlignedPaddedState X (7::Z) 0 1 0 6 2 0 := by
    simpa only [hT] using hNext
  have hReverse : exitCarry X.reverse 1=0 := hXMap.source_reverse
  have hCWord : C=12::7::X := by
    simpa only [hX,hDword,hY] using hWord
  have hAligned : aligned C 0 1=4::15::aligned X 0 1 := by
    simp only [hCWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hBit : exitCarry (aligned X 0 1).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun a ha => hXMap.image_bounded a (List.mem_reverse.mp ha))
  have hBits : exitCarry (aligned X 0 1).reverse 0=0 ∨
      exitCarry (aligned X 0 1).reverse 0=1 := by omega
  have hExact : paddedScan (aligned X 0 1) 1 0
      (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z := by
    have h := congrArg (fun L : List Nat => L.drop 2) hScan
    rcases hBits with hI | hI
    all_goals
      simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        List.drop_succ_cons,List.drop_zero] using h
  exact ⟨X,hCWord,hXState,hXMap,hExact⟩

#print axioms phase6_terminal_six_eleven_ten
end B581PhaseSixSevenTail
end UniformCapLeftTailDynamics
