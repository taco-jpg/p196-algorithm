import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The distinct two/five tenth cell, retaining its actual outer inlet.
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
namespace B581Q9TwoFivePhaseEightTenth

def PhaseEightTwoFiveLeftTenth (C H : List Nat) : Prop :=
  (∃ W, C=2::W ∧ Terminal16State (W++[10]) 0 ∧
    AlignedPaddedState W (H++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned W 0 0) 0 0
      (4+exitCarry (aligned W 0 0).reverse 0) 8=H++[16]) ∨
  (∃ W, C=6::W ∧ Terminal16State (W++[10]) 4 ∧
    AlignedPaddedState W (H++[16]) 0 0 0 4 8 1 ∧
    paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16])

theorem phase8_state_two_tenth_five
    (C H : List Nat)
    (hState : Terminal16State (C++[10]) 2)
    (hMap : AlignedPaddedState C (5::(H++[16])) 0 0 0 1 8 0)
    (hScan : paddedScan (aligned C 0 0) 1 0
      (exitCarry (aligned C 0 0).reverse 0) 8=5::(H++[16])) :
    PhaseEightTwoFiveLeftTenth C H := by
  have hNonempty : H++[16]≠[] := by
    intro hNil
    have h := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  obtain ⟨x,W,r,k,hWord,hx,hr,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step C (H++[16]) 0 0 0 1 8 0 4
      hMap hNonempty (by decide) (by decide)
  have hCases : (x=2 ∧ r=0) ∨ (x=6 ∧ r=1) := by omega
  have hImageBit : exitCarry (aligned W 0 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun z hz => hNext.image_bounded z (List.mem_reverse.mp hz))
  unfold PhaseEightTwoFiveLeftTenth
  rcases hCases with ⟨hX,hR⟩ | ⟨hX,hR⟩
  · have hWReverse : exitCarry W.reverse 0=0 := by
      simpa only [hR] using hNext.source_reverse
    have hForm : aligned C 0 0=4::aligned W 0 0 := by
      simp only [hWord,hX,aligned_cons,hWReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hMod : (4+exitCarry (aligned W 0 0).reverse 0)%10=
        4+exitCarry (aligned W 0 0).reverse 0 := by omega
    have hExact : paddedScan (aligned W 0 0) 0 0
        (4+exitCarry (aligned W 0 0).reverse 0) 8=H++[16] := by
      have h := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hMod] using h
    have hTailState : Terminal16State (W++[10]) 0 :=
      terminal16_normal_step (W++[10]) 2 2
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    exact Or.inl ⟨W,by simpa only [hX] using hWord,hTailState,
      by simpa only [hR] using hNext,hExact⟩
  · have hWReverse : exitCarry W.reverse 0=1 := by
      simpa only [hR] using hNext.source_reverse
    have hForm : aligned C 0 0=13::aligned W 0 0 := by
      simp only [hWord,hX,aligned_cons,hWReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hMod : (13+exitCarry (aligned W 0 0).reverse 0)%10=
        3+exitCarry (aligned W 0 0).reverse 0 := by omega
    have hExact : paddedScan (aligned W 0 0) 1 0
        (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16] := by
      have h := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,
        Nat.reduceAdd,Nat.reduceDiv,hMod] using h
    have hTailState : Terminal16State (W++[10]) 4 :=
      terminal16_normal_step (W++[10]) 2 6
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    exact Or.inr ⟨W,by simpa only [hX] using hWord,hTailState,
      by simpa only [hR] using hNext,hExact⟩

theorem phase8_state_six_low_one_tenth_five
    (C H : List Nat)
    (hState : Terminal16State (C++[10]) 6)
    (hMap : AlignedPaddedState C (5::(H++[16])) 1 0 0 1 8 0)
    (hScan : paddedScan (aligned C 1 0) 0 0
      (1+exitCarry (aligned C 1 0).reverse 0) 8=5::(H++[16])) :
    ∃ W, C=6::W ∧ Terminal16State (W++[10]) 0 ∧
      AlignedPaddedState W (H++[16]) 0 0 0 4 8 0 ∧
      paddedScan (aligned W 0 0) 1 0
        (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16] := by
  have hNonempty : H++[16]≠[] := by
    intro hNil
    have h := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  obtain ⟨x,W,r,k,hWord,hx,hr,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step C (H++[16]) 1 0 0 1 8 0 4
      hMap hNonempty (by decide) (by decide)
  have hLower : 6≤x+1 := by
    have h := (terminal16_head_bounds (C++[10]) 6 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using h
  have hX : x=6 := by omega
  have hR : r=0 := by omega
  have hWReverse : exitCarry W.reverse 0=0 := by
    simpa only [hR] using hNext.source_reverse
  have hImageBit : exitCarry (aligned W 0 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun z hz => hNext.image_bounded z (List.mem_reverse.mp hz))
  have hForm : aligned C 1 0=13::aligned W 0 0 := by
    simp only [hWord,hX,aligned_cons,hWReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hMod : (13+exitCarry (aligned W 0 0).reverse 0)%10=
      3+exitCarry (aligned W 0 0).reverse 0 := by omega
  have hExact : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16] := by
    have h := congrArg List.tail hScan
    simpa only [hForm,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hMod] using h
  have hTailState : Terminal16State (W++[10]) 0 :=
    terminal16_normal_step (W++[10]) 6 6
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  exact ⟨W,by simpa only [hX] using hWord,hTailState,
    by simpa only [hR] using hNext,hExact⟩

#print axioms phase8_state_two_tenth_five
#print axioms phase8_state_six_low_one_tenth_five
end B581Q9TwoFivePhaseEightTenth
end UniformCapLeftTailDynamics
