import P196.UniformCapLeftTailDynamics.RootEightFullPaddedPrefixMembership
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenReversePrefixBounds

/-! A three-cell obstruction for the SAME Q13 predecessor interface.
The exact inverse retains all duplicate rows.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open PhaseSixteenTwentyFourHighSevenLateClassification
open TerminalSixteenReversePrefixBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseElevenThirteenTwoEightFifteenCertificate

theorem phase13_two_eight_fifteen_preimages :
    inv [2,8,15] [] 1 1 2=
      [[9,13,13],[9,13,13],[9,13,17],[9,13,17],
       [9,18,3],[9,18,3],[9,18,7],[9,18,7]] := by
  decide +kernel

theorem nine_thirteen_thirteen_strong_rejected :
    terminal16StrongPrefixPossible [9,13,13] 6=false := by
  decide +kernel

theorem nine_thirteen_seventeen_strong_rejected :
    terminal16StrongPrefixPossible [9,13,17] 6=false := by
  decide +kernel

theorem nine_eighteen_three_strong_rejected :
    terminal16StrongPrefixPossible [9,18,3] 6=false := by
  decide +kernel

theorem nine_eighteen_seven_strong_rejected :
    terminal16StrongPrefixPossible [9,18,7] 6=false := by
  decide +kernel

theorem phase13_two_eight_fifteen_membership_false
    (D : List Nat)
    (hMem : D∈inv [2,8,15] [] 1 1 2)
    (hKeep : terminal16StrongPrefixPossible D 6=true) : False := by
  have hCases :
      D=[9,13,13] ∨ D=[9,13,13] ∨ D=[9,13,17] ∨ D=[9,13,17] ∨
      D=[9,18,3] ∨ D=[9,18,3] ∨ D=[9,18,7] ∨ D=[9,18,7] := by
    simpa only [phase13_two_eight_fifteen_preimages,
      List.mem_cons,List.not_mem_nil,or_false] using hMem
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hBad : (false : Bool)=true := by
      simpa only [nine_thirteen_thirteen_strong_rejected,
        nine_thirteen_seventeen_strong_rejected,
        nine_eighteen_three_strong_rejected,
        nine_eighteen_seven_strong_rejected] using hKeep
    cases hBad

#print axioms phase13_two_eight_fifteen_preimages
#print axioms nine_thirteen_thirteen_strong_rejected
#print axioms nine_thirteen_seventeen_strong_rejected
#print axioms nine_eighteen_three_strong_rejected
#print axioms nine_eighteen_seven_strong_rejected
#print axioms phase13_two_eight_fifteen_membership_false
end PhaseElevenThirteenTwoEightFifteenCertificate
end UniformCapLeftTailDynamics
