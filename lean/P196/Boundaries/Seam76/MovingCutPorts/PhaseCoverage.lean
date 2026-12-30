import P196.Boundaries.Seam76.MovingCutPorts.PhysicalOdd
import P196.Boundaries.Seam76.MovingCutPorts.PhysicalEven

namespace N76MovingCutPhysical
open N76CycleLift N76Construction N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def movingPhases : List Nat := List.ofFn (fun i : Fin 10 => (leftCuts i).phase)
def oddMovingPhases : List Nat := List.ofFn (fun i : Fin 6 => (oddCuts i).phase)
def evenMovingPhases : List Nat := List.ofFn evenPhases

private theorem stored_moving_phase_iff : ∀ t : Fin 76,
    (WidthFour.frames.getD t.val (WidthFour.actualFrame 0)).move = 1 ↔
      t.val ∈ movingPhases := by decide +kernel

/-- The listed ten phases exhaust the actual moving cuts of the original
76-phase fixture. This uses the already-checked complete frame equality. -/
theorem moving_phase_iff (t : Fin 76) :
    seamMove t.val = 1 ↔ t.val ∈ movingPhases := by
  have hf := congrArg WidthFour.Frame.move (WidthFour.frames_checked t)
  change seamMove t.val = (WidthFour.frames.getD t.val (WidthFour.actualFrame 0)).move at hf
  rw [hf]
  exact stored_moving_phase_iff t

theorem moving_phases_distinct : ∀ i j : Fin 10,
    (leftCuts i).phase = (leftCuts j).phase → i = j := by decide +kernel

theorem odd_phases_exact : ∀ t : Fin 76,
    (t.val ∈ movingPhases ∧ t.val % 2 = 1) ↔
      t.val ∈ oddMovingPhases := by decide +kernel

theorem even_phases_exact : ∀ t : Fin 76,
    (t.val ∈ movingPhases ∧ t.val % 2 = 0) ↔
      t.val ∈ evenMovingPhases := by decide +kernel

#print axioms moving_phase_iff
#print axioms moving_phases_distinct
#print axioms odd_phases_exact
#print axioms even_phases_exact
end N76MovingCutPhysical
