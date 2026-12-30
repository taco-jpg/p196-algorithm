import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFiveSmallHeadStep

/-! Coupling the middle two/five phase8 residual to the target3 phase10 arm.
All source words, source suffixes[10]/[16,16], and complete maps survive.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Q9TwoFiveSmallHeadStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFiveMiddleCoupling

theorem phase8_state_four_ten_transport
    (W V : List Nat)
    (hState : Terminal16State (W++[10]) 4)
    (hMap : AlignedPaddedState W (10::(V++[16])) 0 0 0 4 8 1)
    (hScan : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=10::(V++[16])) :
    ∃ F, W=13::F ∧ Terminal16State (F++[10]) 9 ∧
      AlignedPaddedState F (V++[16]) 1 0 0 6 8 0 ∧
      paddedScan (aligned F 1 0) 0 0
        (6+exitCarry (aligned F 1 0).reverse 0) 8=V++[16] := by
  have hNonempty : V++[16]≠[] := by
    intro hz
    have h := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  obtain ⟨x,F,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step W (V++[16]) 0 0 0 4 8 1 6
      hMap hNonempty (by decide) (by decide)
  have hUpper : x≤14 := by
    have h := (terminal16_head_bounds (W++[10]) 4 hState).2
    simpa only [hWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
  have hX : x=13 := by omega
  have hS : s=0 := by omega
  have hReverse : exitCarry F.reverse 0=0 := by
    simpa only [hS] using hNext.source_reverse
  have hTailMap : AlignedPaddedState F (V++[16]) 1 0 0 6 8 0 := by
    simpa only [hS] using hNext
  have hImageBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun z hz => hTailMap.image_bounded z (List.mem_reverse.mp hz))
  have hAligned : aligned W 0 0=6::aligned F 1 0 := by
    simp only [hWord,hX,aligned_cons,hReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hMod : (6+exitCarry (aligned F 1 0).reverse 0)%10=
      6+exitCarry (aligned F 1 0).reverse 0 := by omega
  have hExact : paddedScan (aligned F 1 0) 0 0
      (6+exitCarry (aligned F 1 0).reverse 0) 8=V++[16] := by
    have h := congrArg List.tail hScan
    simpa only [hAligned,padded_scan_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv,hMod] using h
  have hTailState : Terminal16State (F++[10]) 9 :=
    terminal16_normal_step (F++[10]) 4 13
      (by simpa only [hWord,hX,List.cons_append] using hState)
      (by decide) (by decide)
  exact ⟨F,by simpa only [hX] using hWord,hTailState,hTailMap,hExact⟩

theorem phase8_state_nine_low_one_eleven_thirteen_impossible
    (F E : List Nat) (y : Nat)
    (hy : y=11 ∨ y=13)
    (hState : Terminal16State (F++[10]) 9)
    (hMap : AlignedPaddedState F (y::(E++[16])) 1 0 0 6 8 0) :
    False := by
  have hNonempty : E++[16]≠[] := by
    intro hz
    have h := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at h
    omega
  have hLower : ∀ x T, F=x::T → 9≤x+1 := by
    intro x T hWord
    have h := (terminal16_head_bounds (F++[10]) 9 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using h
  rcases hy with rfl | rfl
  · obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step F (E++[16]) 1 0 0 6 8 0 5
        hMap hNonempty (by decide) (by decide)
    have h := hLower x T hWord
    omega
  · obtain ⟨x,T,s,k,hWord,hx,hs,hk,hCell,hNext⟩ :=
      aligned_padded_normal_step F (E++[16]) 1 0 0 6 8 0 7
        hMap hNonempty (by decide) (by decide)
    have h := hLower x T hWord
    omega

theorem phase8_middle_phase10_small_head_coupled
    (W V D : List Nat) (y : Nat)
    (hState : Terminal16State (W++[10]) 4)
    (hMap : AlignedPaddedState W (10::(V++[16])) 0 0 0 4 8 1)
    (hScan : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=10::(V++[16]))
    (hStep : PhaseTenTwoFiveSmallHeadStep V D y) :
    y=4 ∧ ∃ F E, W=13::F ∧ V=15::E ∧
      Terminal16State (F++[10]) 9 ∧
      Terminal16State (E++[16,16]) 9 ∧
      AlignedPaddedState F ((15::E)++[16]) 1 0 0 6 8 0 ∧
      AlignedPaddedState E (D++[10]) 1 1 1 3 4 1 ∧
      paddedScan (aligned F 1 0) 0 0
        (6+exitCarry (aligned F 1 0).reverse 0) 8=(15::E)++[16] := by
  obtain ⟨F,hW,hFState,hFMap,hFScan⟩ :=
    phase8_state_four_ten_transport W V hState hMap hScan
  rcases hStep with ⟨hy,E,hV,hEState,hEMap⟩ |
      ⟨hy,E,hV,hEState,hEMap⟩ |
      ⟨hy,E,hV,hEState,hEMap⟩ |
      ⟨hy,E,hV,hEState,hEMap⟩
  · exact False.elim
      (phase8_state_nine_low_one_eleven_thirteen_impossible F E 11
        (Or.inl rfl) hFState
        (by simpa only [hV,List.cons_append] using hFMap))
  · exact ⟨hy,F,E,hW,hV,hFState,hEState,
      by simpa only [hV] using hFMap,hEMap,
      by simpa only [hV] using hFScan⟩
  · exact False.elim
      (phase8_state_nine_low_one_eleven_thirteen_impossible F E 13
        (Or.inr rfl) hFState
        (by simpa only [hV,List.cons_append] using hFMap))
  · exact False.elim
      (phase8_state_nine_low_one_eleven_thirteen_impossible F E 13
        (Or.inr rfl) hFState
        (by simpa only [hV,List.cons_append] using hFMap))

#print axioms phase8_state_four_ten_transport
#print axioms phase8_state_nine_low_one_eleven_thirteen_impossible
#print axioms phase8_middle_phase10_small_head_coupled
end B581Q9TwoFiveMiddleCoupling
end UniformCapLeftTailDynamics
