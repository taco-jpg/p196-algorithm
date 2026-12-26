import P196.Boundaries.Seam76.MovingCutPorts.RightProjection
import P196.Boundaries.Seam76.DeterministicSuccessor.NextSeam
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourFrames

/-! Original-checker integration of the previously checked moving-cut table.
All carries in the conclusion are obtained from the original normalization.
No source width or independent port stream is assumed. -/
namespace N76MovingCutPhysical

open MovingWall N76AssemblyMod11 N76CycleLift N76Construction
open N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem norm_eq_actual (Q : List Nat) (c : Nat) :
    N76MovingCutPorts.norm Q c = Agent120.Neutral.norm 10 Q c := by
  induction Q generalizing c with
  | nil => rfl
  | cons a A ih =>
    simp only [N76MovingCutPorts.norm, carry, digit, Agent120.Neutral.norm, ih]

def LeftFrameOK (i : Fin 10) (f : WidthFour.Frame) : Prop :=
  f.lowIn = (leftCuts i).inlet ∧ f.move = 1 ∧
  f.targetLeft = [(leftCuts i).target] ∧
  ∀ e : Fin 2,
    (if e.val = 0 then f.highLeft0 else f.highLeft1) =
      (leftCuts i).highPrefix e.val ∧
    (if e.val = 0 then f.prefix0 else f.prefix1) =
      (leftCuts i).exitOK e.val

instance (i : Fin 10) (f : WidthFour.Frame) : Decidable (LeftFrameOK i f) := by
  unfold LeftFrameOK
  infer_instance

theorem left_phases_lt : ∀ i : Fin 10, (leftCuts i).phase < 76 := by decide +kernel

private theorem stored_left_frames : ∀ i : Fin 10,
    LeftFrameOK i (WidthFour.frames.getD (leftCuts i).phase (WidthFour.actualFrame 0)) :=
  by decide +kernel

theorem actual_left_frames (i : Fin 10) :
    LeftFrameOK i (WidthFour.actualFrame (leftCuts i).phase) := by
  rw [WidthFour.frames_checked ⟨(leftCuts i).phase, left_phases_lt i⟩]
  exact stored_left_frames i

/-- The ten table entries constrain every actual nonempty source accepted by
the original localEdge. The inward carry is normalized from the entire
reversed remainder; the high exit is normalized from the whole source. -/
theorem accepted_left_cut (i : Fin 10) (a : Nat) (A Z : List Nat)
    (hE : mwedgeOK 10 (localEdge (leftCuts i).phase (a :: A) Z) = true) :
    (a, (Agent120.Neutral.norm 10 A.reverse (highInlet (leftCuts i).phase 0)).2,
      (seamHigh (leftCuts i).phase (a :: A)).2) ∈ (leftCuts i).allowed := by
  let t := (leftCuts i).phase
  have ht : t < 456 := by have h := left_phases_lt i; dsimp [t]; omega
  have hg := ((accepted_iff_nextSeam t ht (a :: A) Z).mp hE).1
  have ha : a ≤ 18 := hg.1 a (by simp)
  have hA : ∀ x ∈ A, x ≤ 18 := by
    intro x hx; exact hg.1 x (by simp [hx])
  have he := seamHigh_exit_le t (a :: A) hg.1
  have hb : (seamHigh t (a :: A)).2 = 0 ∨ (seamHigh t (a :: A)).2 = 1 := by omega
  obtain ⟨hl, hm, htarget, hports⟩ := actual_left_frames i
  have hpdata := hports ⟨(seamHigh t (a :: A)).2, by omega⟩
  have hleft : highLeft t (seamHigh t (a :: A)).2 =
      (leftCuts i).highPrefix (seamHigh t (a :: A)).2 := by
    rcases hb with h | h <;>
      simpa only [WidthFour.actualFrame, h, Nat.one_ne_zero, ite_true, ite_false]
        using hpdata.1
  have hprefix : decide (prefixMatches t (seamHigh t (a :: A)).2) =
      (leftCuts i).exitOK (seamHigh t (a :: A)).2 := by
    rcases hb with h | h <;>
      simpa only [WidthFour.actualFrame, h, Nat.one_ne_zero, ite_true, ite_false]
        using hpdata.2
  have hp : (leftCuts i).exitOK
      (N76MovingCutPorts.norm (a :: A).reverse (highInlet t 0)).2 = true := by
    rw [norm_eq_actual]
    change (leftCuts i).exitOK (seamHigh t (a :: A)).2 = true
    rw [← hprefix]
    exact decide_eq_true hg.2.1
  have hw := hg.2.2.1
  change (middleWindow t (a :: A)).take (seamMove t) = targetLeft t at hw
  change lowInlet t = (leftCuts i).inlet at hl
  change seamMove t = 1 at hm
  change targetLeft t = [(leftCuts i).target] at htarget
  unfold middleWindow middleOut at hw
  rw [hm, htarget, hleft] at hw
  simp only [seamLow, seamHigh] at hw
  rw [hl] at hw
  have hproj := left_window_projection i a A (highInlet t 0)
    (lowHead t (seamLow t (a :: A)).2)
    (highRight t (seamLow t (a :: A)).2)
    ha hA (highInlet_le t 0 (by decide)) hp
    (by simpa only [norm_eq_actual, seamLow, hl, List.append_assoc] using hw)
  simpa only [norm_eq_actual, seamHigh] using hproj

#print axioms norm_eq_actual
#print axioms left_phases_lt
#print axioms actual_left_frames
#print axioms accepted_left_cut
end N76MovingCutPhysical
