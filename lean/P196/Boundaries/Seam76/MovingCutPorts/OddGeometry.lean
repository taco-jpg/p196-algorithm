import P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft

namespace N76MovingCutPhysical
open MovingWall N76AssemblyMod11 N76CycleLift N76Construction N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def portLow (f : WidthFour.Frame) (e : Nat) : List Nat :=
  if e = 0 then f.lowHead0 else f.lowHead1
def portLeft (f : WidthFour.Frame) (e : Nat) : List Nat :=
  if e = 0 then f.highLeft0 else f.highLeft1
def portRight (f : WidthFour.Frame) (e : Nat) : List Nat :=
  if e = 0 then f.highRight0 else f.highRight1

theorem portLow_actual (t e : Nat) (he : e ≤ 1) :
    portLow (WidthFour.actualFrame t) e = lowHead t e := by
  have h : e = 0 ∨ e = 1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem portLeft_actual (t e : Nat) (he : e ≤ 1) :
    portLeft (WidthFour.actualFrame t) e = highLeft t e := by
  have h : e = 0 ∨ e = 1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem portRight_actual (t e : Nat) (he : e ≤ 1) :
    portRight (WidthFour.actualFrame t) e = highRight t e := by
  have h : e = 0 ∨ e = 1 := by omega
  rcases h with rfl | rfl <;> rfl

def oddNextPhase (i : Fin 6) : Nat := ((oddCuts i).phase + 1) % 76

def OddFrameOK (i : Fin 6) (f g : WidthFour.Frame) : Prop :=
  f.targetRight = [] ∧ g.targetLeft = [] ∧
  g.targetRight = [(oddCuts i).nextTarget] ∧
  g.highIn = (oddCuts i).nextHighIn ∧
  ∀ e h : Fin 2,
    portLeft f h.val = [] ∧
    portLow f e.val = [(portLow f e.val).headD 0] ∧
    portRight f e.val = [(portRight f e.val).headD 0] ∧
    (portLow f e.val).headD 0 + (portRight f e.val).headD 0 =
      (oddCuts i).newTail e.val ∧
    portLow g e.val = [if e.val = 0 then (oddCuts i).nextLowHead0
      else (oddCuts i).nextLowHead1] ∧
    portLeft g h.val = [(portLeft g h.val).headD 0] ∧
    portRight g e.val = []

instance (i : Fin 6) (f g : WidthFour.Frame) : Decidable (OddFrameOK i f g) := by
  unfold OddFrameOK
  infer_instance

theorem odd_phases_lt : ∀ i : Fin 6, (oddCuts i).phase < 76 := by decide +kernel

private theorem stored_odd_frames : ∀ i : Fin 6,
    OddFrameOK i
      (WidthFour.frames.getD (oddCuts i).phase (WidthFour.actualFrame 0))
      (WidthFour.frames.getD (oddNextPhase i) (WidthFour.actualFrame 0)) :=
  by decide +kernel

theorem actual_odd_frames (i : Fin 6) :
    OddFrameOK i (WidthFour.actualFrame (oddCuts i).phase)
      (WidthFour.actualFrame (oddNextPhase i)) := by
  have hn : oddNextPhase i < 76 := Nat.mod_lt _ (by decide)
  rw [WidthFour.frames_checked ⟨(oddCuts i).phase, odd_phases_lt i⟩,
    WidthFour.frames_checked ⟨oddNextPhase i, hn⟩]
  exact stored_odd_frames i

/-- The canonical phase after75 is obtained from the actual phase76 edge by
the established original-checker transport. No seam row is identified with
an earlier row by this theorem. -/
theorem next_phase_mod76 (t : Nat) (ht : t < 76) (Q Z : List Nat)
    (hE : mwedgeOK 10 (localEdge (t + 1) Q Z) = true) :
    mwedgeOK 10 (localEdge ((t + 1) % 76) Q Z) = true := by
  by_cases hn : t + 1 < 76
  · simpa only [Nat.mod_eq_of_lt hn] using hE
  · have heq : t + 1 = 76 := by omega
    have hb := ((accepted_iff_nextSeam (t + 1) (by omega) Q Z).mp hE).1.1
    have hs := localEdge_shift76_variable 0 (by decide) Q Z hb
    rw [heq] at hE ⊢
    exact hs.mp hE

theorem next_low_mod76 (t : Nat) (ht : t < 76) (Q : List Nat) :
    seamLow ((t + 1) % 76) Q = seamLow (t + 1) Q := by
  by_cases hn : t + 1 < 76
  · rw [Nat.mod_eq_of_lt hn]
  · have heq : t + 1 = 76 := by omega
    rw [heq]
    exact (seamLow_shift76 0 Q).symm

#print axioms actual_odd_frames
#print axioms next_phase_mod76
#print axioms next_low_mod76
end N76MovingCutPhysical
