import P196.UniformCapLeftTailDynamics.LeftForwardCheck

/-! The seventeen residual seven-cell words fail the COMPLETE original
physical LEFT checker. Domain coverage is a separate actual-root consumer. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def rootEightWidthSevenCandidates : List (List Nat) := [
  [17,8,1,0,8,6,2],
  [8,0,2,0,8,6,2],
  [8,11,2,0,8,6,2],
  [17,9,2,0,8,6,2],
  [18,10,2,0,8,6,2],
  [8,2,4,0,8,6,2],
  [8,13,4,0,8,6,2],
  [17,0,4,0,8,6,2],
  [17,11,4,0,8,6,2],
  [18,1,4,0,8,6,2],
  [18,12,4,0,8,6,2],
  [8,4,6,0,8,6,2],
  [8,15,6,0,8,6,2],
  [17,2,6,0,8,6,2],
  [17,13,6,0,8,6,2],
  [18,3,6,0,8,6,2],
  [18,14,6,0,8,6,2]
]

private theorem root_eight_width_seven_candidates_checked :
    rootEightWidthSevenCandidates.all
      (fun q => decide (leftSurvivesB 0 0 q 13=false))=true := by
  decide +kernel

/-- Exact original returning caps cannot begin with any listed word. -/
theorem returning_left_root_eight_width_seven_candidate_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hroot : Q 0∈rootEightWidthSevenCandidates) : False := by
  have hf : leftSurvivesB 0 0 (Q 0) 13=false :=
    of_decide_eq_true (List.all_eq_true.mp
      root_eight_width_seven_candidates_checked (Q 0) hroot)
  have ht := returning_left_survives_initial 0 Q h 13 (by decide)
  rw [ht] at hf
  cases hf

#print axioms returning_left_root_eight_width_seven_candidate_rejected
end UniformCapLeftTailDynamics
