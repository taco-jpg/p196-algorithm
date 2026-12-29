import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSixFourteenZeroFiveCertificate

/-! Exclude two three-cell prefixes of the SAME actual Q13 word.
The complete returning-state parent is retained first. The assumed prefix
itself supplies length3; no nine-cell or additional source-head premise
is introduced. The inherited Q11 terminal suffix remains [10,13].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTenTwelveSameWordTerminalState
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenSixFourteenZeroFiveCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenSixFourteenZeroFiveActualExclusion

private theorem three_cell_bad_prefix_length
    (L : List Nat)
    (hCases : L.take 3=[6,14,0] ∨ L.take 3=[6,14,5]) :
    3≤L.length := by
  rcases hCases with hZero | hFive
  · have hLength := congrArg List.length hZero
    simp only [List.length_take,List.length_cons,List.length_nil] at hLength
    omega
  · have hLength := congrArg List.length hFive
    simp only [List.length_take,List.length_cons,List.length_nil] at hLength
    omega

theorem phase10_state_phase13_zero_five_false
    (Q : Nat → List Nat) (B : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B)
    (hCases : (Q 13).take 3=[6,14,0] ∨ (Q 13).take 3=[6,14,5]) :
    False := by
  have hLength : 3≤(Q 13).length :=
    three_cell_bad_prefix_length (Q 13) hCases
  have hPrefix :=
    phase11_phase13_predecessor_prefix Q B 3 hState hLength
  exact phase13_zero_five_memberships_false
    ((Q 11).take 3) ((Q 13).take 3) hCases
    hPrefix.2.2.2.1 hPrefix.2.2.2.2

theorem phase10_state_phase13_zero_five_excluded
    (Q : Nat → List Nat) (B : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B) :
    PhaseTenTwelveSameWordState Q B ∧
      (Q 13).take 3≠[6,14,0] ∧ (Q 13).take 3≠[6,14,5] := by
  refine ⟨hState,?_,?_⟩
  · intro hZero
    exact phase10_state_phase13_zero_five_false Q B hState (Or.inl hZero)
  · intro hFive
    exact phase10_state_phase13_zero_five_false Q B hState (Or.inr hFive)

theorem returning_phase13_zero_five_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseTenTwelveSameWordState Q B ∧
      (Q 13).take 3≠[6,14,0] ∧ (Q 13).take 3≠[6,14,5] := by
  obtain ⟨B,hState⟩ := returning_phase10_phase12_same_word Q h
  exact ⟨B,phase10_state_phase13_zero_five_excluded Q B hState⟩

#print axioms three_cell_bad_prefix_length
#print axioms phase10_state_phase13_zero_five_false
#print axioms phase10_state_phase13_zero_five_excluded
#print axioms returning_phase13_zero_five_excluded
end PhaseElevenThirteenSixFourteenZeroFiveActualExclusion
end UniformCapLeftTailDynamics
