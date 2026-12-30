import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The next phase10 cell in the two/five, target3 branch.
All terminal suffixes and the complete remaining map are retained.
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
namespace B581Q9TwoFiveSmallHeadStep

def PhaseTenTwoFiveSmallHeadStep (V D : List Nat) (y : Nat) : Prop :=
  (y=4 ∧ ∃ W, V=11::W ∧ Terminal16State (W++[16,16]) 5 ∧
    AlignedPaddedState W (D++[10]) 1 1 1 3 4 0) ∨
  (y=4 ∧ ∃ W, V=15::W ∧ Terminal16State (W++[16,16]) 9 ∧
    AlignedPaddedState W (D++[10]) 1 1 1 3 4 1) ∨
  (y=8 ∧ ∃ W, V=13::W ∧ Terminal16State (W++[16,16]) 7 ∧
    AlignedPaddedState W (D++[10]) 1 1 1 7 4 0) ∨
  (y=9 ∧ ∃ W, V=13::W ∧ Terminal16State (W++[16,16]) 7 ∧
    AlignedPaddedState W (D++[10]) 1 1 1 8 4 1)

theorem phase10_state_six_small_head_step
    (V D : List Nat) (y : Nat)
    (hy : y=4 ∨ y=8 ∨ y=9)
    (hState : Terminal16State (V++[16,16]) 6)
    (hMap : AlignedPaddedState V ((y::D)++[10]) 1 1 1 1 4 1) :
    PhaseTenTwoFiveSmallHeadStep V D y := by
  have hNonempty : D++[10]≠[] := by
    intro hNil
    have h := congrArg List.length hNil
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  have hBound : ∀ x W, V=x::W → x≤16 := by
    intro x W hWord
    have h := (terminal16_head_bounds (V++[16,16]) 6 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
  unfold PhaseTenTwoFiveSmallHeadStep
  rcases hy with rfl | rfl | rfl
  · have hM : AlignedPaddedState V (4::(D++[10])) 1 1 1 1 4 1 := by
      simpa only [List.cons_append] using hMap
    obtain ⟨x,W,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step V (D++[10]) 1 1 1 1 4 1 3
        hM hNonempty (by decide) (by decide)
    have hCases : (x=11 ∧ s=0) ∨ (x=15 ∧ s=1) := by omega
    rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
    · have hStateEleven : Terminal16State (11::(W++[16,16])) 6 := by
        simpa only [hWord,hX,List.cons_append] using hState
      have hTailState : Terminal16State (W++[16,16]) 5 :=
        terminal16_normal_step (W++[16,16]) 6 11
          hStateEleven (by decide) (by decide)
      exact Or.inl ⟨rfl,W,by simpa only [hX] using hWord,
        hTailState,by simpa only [hS] using hNext⟩
    · have hStateFifteen : Terminal16State (15::(W++[16,16])) 6 := by
        simpa only [hWord,hX,List.cons_append] using hState
      have hTailState : Terminal16State (W++[16,16]) 9 :=
        terminal16_normal_step (W++[16,16]) 6 15
          hStateFifteen (by decide) (by decide)
      exact Or.inr (Or.inl ⟨rfl,W,by simpa only [hX] using hWord,
        hTailState,by simpa only [hS] using hNext⟩)
  · have hM : AlignedPaddedState V (8::(D++[10])) 1 1 1 1 4 1 := by
      simpa only [List.cons_append] using hMap
    obtain ⟨x,W,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step V (D++[10]) 1 1 1 1 4 1 7
        hM hNonempty (by decide) (by decide)
    have hUpper := hBound x W hWord
    have hX : x=13 := by omega
    have hS : s=0 := by omega
    have hStateThirteen : Terminal16State (13::(W++[16,16])) 6 := by
      simpa only [hWord,hX,List.cons_append] using hState
    have hTailState : Terminal16State (W++[16,16]) 7 :=
      terminal16_normal_step (W++[16,16]) 6 13
        hStateThirteen (by decide) (by decide)
    exact Or.inr (Or.inr (Or.inl ⟨rfl,W,
      by simpa only [hX] using hWord,hTailState,
      by simpa only [hS] using hNext⟩))
  · have hM : AlignedPaddedState V (9::(D++[10])) 1 1 1 1 4 1 := by
      simpa only [List.cons_append] using hMap
    obtain ⟨x,W,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step V (D++[10]) 1 1 1 1 4 1 8
        hM hNonempty (by decide) (by decide)
    have hUpper := hBound x W hWord
    have hX : x=13 := by omega
    have hS : s=1 := by omega
    have hStateThirteen : Terminal16State (13::(W++[16,16])) 6 := by
      simpa only [hWord,hX,List.cons_append] using hState
    have hTailState : Terminal16State (W++[16,16]) 7 :=
      terminal16_normal_step (W++[16,16]) 6 13
        hStateThirteen (by decide) (by decide)
    exact Or.inr (Or.inr (Or.inr ⟨rfl,W,
      by simpa only [hX] using hWord,hTailState,
      by simpa only [hS] using hNext⟩))

#print axioms phase10_state_six_small_head_step
end B581Q9TwoFiveSmallHeadStep
end UniformCapLeftTailDynamics
