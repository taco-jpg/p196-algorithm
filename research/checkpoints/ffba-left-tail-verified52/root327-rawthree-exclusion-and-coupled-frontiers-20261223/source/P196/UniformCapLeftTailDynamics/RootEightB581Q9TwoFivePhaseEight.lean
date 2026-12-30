import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFirstSix
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightSharedFirstNine
import P196.UniformCapLeftTailDynamics.RootEightB581Q9TwoFivePhaseEightTenth

/-! Complete phase8 cut for the Q9 two/five prefix.
The extended source V, its literal suffix[10], all three residual terminal
states, and each original scan inlet/pad are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightFirstSix B581Row107PhaseEightSharedFirstNine
open B581Q9TwoFivePhaseEightTenth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Q9TwoFivePhaseEight

def PhaseEightTwoFiveCutData (V H : List Nat) : Prop :=
  (∃ W, V=[11,10,7,8,8,1,2,5,5,2]++W ∧
    Terminal16State (W++[10]) 0 ∧
    AlignedPaddedState W (H++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned W 0 0) 0 0
      (4+exitCarry (aligned W 0 0).reverse 0) 8=H++[16]) ∨
  (∃ W, V=[11,10,7,8,8,1,2,5,5,6]++W ∧
    Terminal16State (W++[10]) 4 ∧
    AlignedPaddedState W (H++[16]) 0 0 0 4 8 1 ∧
    paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16]) ∨
  (∃ W, V=[11,10,7,8,8,1,6,10,10,6]++W ∧
    Terminal16State (W++[10]) 0 ∧
    AlignedPaddedState W (H++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=H++[16])

theorem phase8_q9_two_five_complete_cut
    (V H : List Nat)
    (hV : bounded V)
    (hImage : bounded (aligned V 0 0))
    (hState : Terminal16State (V++[10]) 7)
    (hReverse : exitCarry V.reverse 0=1)
    (hMap : paddedScan (aligned V 0 0) 1 0
      (7+exitCarry (aligned V 0 0).reverse 0) 8=
      [11,4,7,13,14,9,6,5,2,5]++(H++[16])) :
    PhaseEightTwoFiveCutData V H := by
  have hAligned : AlignedPaddedState V
      (11::4::7::13::14::9::6::5::2::5::(H++[16])) 0 0 0 8 8 1 :=
    { source_bounded := hV
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry (aligned V 0 0).reverse 0,by decide,
        by omega,by simpa only [List.cons_append,List.nil_append] using hMap⟩ }
  obtain ⟨T,hVword,hTState,hTMap⟩ :=
    phase8_prefix_eight_first_six V (2::5::(H++[16]))
      (by simp) hState hAligned
  have hNine := phase8_shared_first_nine T (5::(H++[16]))
    (by simp) hTState hTMap
  unfold PhaseEightTwoFiveCutData
  rcases hNine with ⟨C,hTword,hCState,hCMap,hCScan⟩ |
      ⟨C,hTword,hCState,hCMap,hCScan⟩
  · rcases phase8_state_two_tenth_five C H hCState hCMap hCScan with
      ⟨W,hCword,hWState,hWMap,hWScan⟩ |
      ⟨W,hCword,hWState,hWMap,hWScan⟩
    · have hWord : V=[11,10,7,8,8,1,2,5,5,2]++W := by
        rw [hVword,hTword,hCword]
        rfl
      exact Or.inl ⟨W,hWord,hWState,hWMap,hWScan⟩
    · have hWord : V=[11,10,7,8,8,1,2,5,5,6]++W := by
        rw [hVword,hTword,hCword]
        rfl
      exact Or.inr (Or.inl ⟨W,hWord,hWState,hWMap,hWScan⟩)
  · obtain ⟨W,hCword,hWState,hWMap,hWScan⟩ :=
      phase8_state_six_low_one_tenth_five C H hCState hCMap hCScan
    have hWord : V=[11,10,7,8,8,1,6,10,10,6]++W := by
      rw [hVword,hTword,hCword]
      rfl
    exact Or.inr (Or.inr ⟨W,hWord,hWState,hWMap,hWScan⟩)

#print axioms phase8_q9_two_five_complete_cut
end B581Q9TwoFivePhaseEight
end UniformCapLeftTailDynamics
