import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenTwoEightFifteenCertificate

/-! The global SAME-Q13 three-cell obstruction.
The complete returning-state parent is retained first.
The prefix assumption itself supplies the only length bound.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTenTwelveSameWordTerminalState
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenTwoEightFifteenCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenTwoEightFifteenActualExclusion

theorem phase10_state_phase13_two_eight_fifteen_false
    (Q : Nat → List Nat) (B : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B)
    (hTake : (Q 13).take 3=[2,8,15]) : False := by
  have hLength : 3≤(Q 13).length := by
    have hCount := congrArg List.length hTake
    simp only [List.length_take,List.length_cons,List.length_nil] at hCount
    omega
  have hPrefix :=
    phase11_phase13_predecessor_prefix Q B 3 hState hLength
  have hMem : (Q 11).take 3∈
      PhaseSixteenTwentyFourHighSevenLateClassification.inv [2,8,15] [] 1 1 2 := by
    simpa only [hTake] using hPrefix.2.2.2.1
  exact phase13_two_eight_fifteen_membership_false
    ((Q 11).take 3) hMem hPrefix.2.2.2.2

theorem phase10_state_phase13_two_eight_fifteen_excluded
    (Q : Nat → List Nat) (B : List Nat)
    (hState : PhaseTenTwelveSameWordState Q B) :
    PhaseTenTwelveSameWordState Q B ∧ (Q 13).take 3≠[2,8,15] := by
  refine ⟨hState,?_⟩
  intro hTake
  exact phase10_state_phase13_two_eight_fifteen_false Q B hState hTake

theorem returning_phase13_two_eight_fifteen_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    ∃ B, PhaseTenTwelveSameWordState Q B ∧ (Q 13).take 3≠[2,8,15] := by
  obtain ⟨B,hState⟩ := returning_phase10_phase12_same_word Q h
  exact ⟨B,phase10_state_phase13_two_eight_fifteen_excluded Q B hState⟩

#print axioms phase10_state_phase13_two_eight_fifteen_false
#print axioms phase10_state_phase13_two_eight_fifteen_excluded
#print axioms returning_phase13_two_eight_fifteen_excluded
end PhaseElevenThirteenTwoEightFifteenActualExclusion
end UniformCapLeftTailDynamics
