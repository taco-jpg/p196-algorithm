import P196.Boundaries.Seam76.MovingCutPorts.OddGeometry

namespace N76MovingCutPhysical
open MovingWall N76AssemblyMod11 N76CycleLift N76Construction N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def evenPhases (i : Fin 4) : Nat := #[22,30,60,68][i]

def EvenFrameOK (f g : WidthFour.Frame) : Prop :=
  f.highIn = 1 ∧ f.targetRight = [] ∧ g.targetLeft = [] ∧
  g.targetRight = [g.targetRight.headD 0] ∧
  ∀ e h : Fin 2,
    portLow f e.val = [e.val] ∧
    portLeft f h.val = [(portLeft f h.val).headD 0] ∧
    portRight f e.val = [] ∧
    portLeft g h.val = [] ∧
    portLow g e.val = [(portLow g e.val).headD 0] ∧
    portRight g e.val = [(portRight g e.val).headD 0] ∧
    ((portLow g e.val).headD 0 + (portRight g e.val).headD 0 =
      g.targetRight.headD 0 ↔ e.val = 0)

instance (f g : WidthFour.Frame) : Decidable (EvenFrameOK f g) := by
  unfold EvenFrameOK
  infer_instance

theorem even_next_phases_lt : ∀ i : Fin 4, evenPhases i + 1 < 76 := by decide +kernel

private theorem stored_even_frames : ∀ i : Fin 4,
    EvenFrameOK
      (WidthFour.frames.getD (evenPhases i) (WidthFour.actualFrame 0))
      (WidthFour.frames.getD (evenPhases i + 1) (WidthFour.actualFrame 0)) :=
  by decide +kernel

theorem actual_even_frames (i : Fin 4) :
    EvenFrameOK (WidthFour.actualFrame (evenPhases i))
      (WidthFour.actualFrame (evenPhases i + 1)) := by
  have hn := even_next_phases_lt i
  rw [WidthFour.frames_checked ⟨evenPhases i, by omega⟩,
    WidthFour.frames_checked ⟨evenPhases i + 1, hn⟩]
  exact stored_even_frames i

#print axioms even_next_phases_lt
#print axioms actual_even_frames
end N76MovingCutPhysical
