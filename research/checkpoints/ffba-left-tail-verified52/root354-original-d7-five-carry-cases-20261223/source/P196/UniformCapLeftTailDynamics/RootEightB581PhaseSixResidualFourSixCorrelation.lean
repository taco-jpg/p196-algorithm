import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Correlate the phase6 states1/6 with the existing phase8 target heads4/6.
The source[10,13] border is literal; Z is the same complete target suffix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixResidualFourSixCorrelation

theorem phase6_terminal_one_target_six_impossible
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (X++[10,13]) 1)
    (hMap : AlignedPaddedState X (6::Z) 1 1 0 2 2 1) : False := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step X Z 1 1 0 2 2 1 4
      hMap hZ (by decide) (by decide)
  have hUpper : x≤11 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 1 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=11 ∧ s=1 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hAReverse : exitCarry A.reverse 1=1 := by
    simpa only [hS] using hTail.source_reverse
  have hPaddedReverse : exitCarry (A++[10,13]).reverse 1=1 :=
    (terminal_ten_thirteen_reverse_one A).trans hAReverse
  have hPadded : bounded (A++[10,13]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hTail.source_bounded a ha
    · simp only [List.mem_cons,List.mem_singleton] at ha
      omega
  have hExcess : Terminal16State (11::(A++[10,13])) 1 := by
    simpa only [hWord,hX,List.cons_append] using hState
  exact terminal16_excess_reverse_impossible (A++[10,13]) 1
    hExcess hPadded hPaddedReverse

theorem phase6_terminal_six_target_four_impossible
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (X++[10,13]) 6)
    (hMap : AlignedPaddedState X (4::Z) 1 1 0 2 2 0) : False := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step X Z 1 1 0 2 2 0 2
      hMap hZ (by decide) (by decide)
  have hLower : 6≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 6 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hValues : x=5 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hAReverse : exitCarry A.reverse 1=0 := by
    simpa only [hS] using hTail.source_reverse
  have hPaddedReverse : exitCarry (A++[10,13]).reverse 1=0 :=
    (terminal_ten_thirteen_reverse_one A).trans hAReverse
  have hDeficit : Terminal16State (5::(A++[10,13])) 6 := by
    simpa only [hWord,hX,List.cons_append] using hState
  exact terminal16_deficit_reverse_zero_impossible (A++[10,13]) 6
    (by decide) hDeficit hPaddedReverse

theorem phase6_terminal_one_target_four_complete_cut
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (X++[10,13]) 1)
    (hMap : AlignedPaddedState X (4::Z) 1 1 0 2 2 1)
    (hExact : paddedScan (aligned X 1 1) 0 0
      (2+exitCarry (aligned X 1 1).reverse 0) 2=4::Z) :
    ∃ A, X=10::A ∧ Terminal16State (A++[10,13]) 9 ∧
      AlignedPaddedState A Z 1 1 0 2 2 1 ∧
      paddedScan (aligned A 1 1) 0 0
        (2+exitCarry (aligned A 1 1).reverse 0) 2=Z := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step X Z 1 1 0 2 2 1 2
      hMap hZ (by decide) (by decide)
  have hUpper : x≤11 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 1 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hValues : x=10 ∧ s=1 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hAMap : AlignedPaddedState A Z 1 1 0 2 2 1 := by
    simpa only [hS] using hTail
  have hAState : Terminal16State (A++[10,13]) 9 :=
    terminal16_normal_step (A++[10,13]) 1 10
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hForm : aligned X 1 1=2::aligned A 1 1 := by
    simp only [hWord,hX,aligned_cons,hAMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hu : exitCarry (aligned A 1 1).reverse 0≤1 :=
    exit_bound (aligned A 1 1).reverse 0 (by decide)
      (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
  have hPad : (2+exitCarry (aligned A 1 1).reverse 0)%10=
      2+exitCarry (aligned A 1 1).reverse 0 := by omega
  have hAExact : paddedScan (aligned A 1 1) 0 0
      (2+exitCarry (aligned A 1 1).reverse 0) 2=Z := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad] using hh
  exact ⟨A,by simpa only [hX] using hWord,hAState,hAMap,hAExact⟩

theorem phase6_terminal_six_target_six_complete_cut
    (X Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (X++[10,13]) 6)
    (hMap : AlignedPaddedState X (6::Z) 1 1 0 2 2 0)
    (hExact : paddedScan (aligned X 1 1) 1 0
      (1+exitCarry (aligned X 1 1).reverse 0) 2=6::Z) :
    ∃ A, X=6::A ∧ Terminal16State (A++[10,13]) 0 ∧
      AlignedPaddedState A Z 0 1 0 4 2 0 ∧
      paddedScan (aligned A 0 1) 1 0
        (3+exitCarry (aligned A 0 1).reverse 0) 2=Z := by
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step X Z 1 1 0 2 2 0 4
      hMap hZ (by decide) (by decide)
  have hLower : 6≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 6 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hValues : x=6 ∧ s=0 := by omega
  obtain ⟨hX,hS⟩ := hValues
  have hAMap : AlignedPaddedState A Z 0 1 0 4 2 0 := by
    simpa only [hS] using hTail
  have hAState : Terminal16State (A++[10,13]) 0 :=
    terminal16_normal_step (A++[10,13]) 6 6
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  have hForm : aligned X 1 1=13::aligned A 0 1 := by
    simp only [hWord,hX,aligned_cons,hAMap.source_reverse,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hu : exitCarry (aligned A 0 1).reverse 0≤1 :=
    exit_bound (aligned A 0 1).reverse 0 (by decide)
      (fun a ha => hAMap.image_bounded a (List.mem_reverse.mp ha))
  have hPad : (13+exitCarry (aligned A 0 1).reverse 0)%10=
      3+exitCarry (aligned A 0 1).reverse 0 := by omega
  have hAExact : paddedScan (aligned A 0 1) 1 0
      (3+exitCarry (aligned A 0 1).reverse 0) 2=Z := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPad] using hh
  exact ⟨A,by simpa only [hX] using hWord,hAState,hAMap,hAExact⟩

#print axioms phase6_terminal_one_target_six_impossible
#print axioms phase6_terminal_six_target_four_impossible
#print axioms phase6_terminal_one_target_four_complete_cut
#print axioms phase6_terminal_six_target_six_complete_cut
end B581PhaseSixResidualFourSixCorrelation
end UniformCapLeftTailDynamics
