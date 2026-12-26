import P196.Boundaries.Seam76.DeterministicSuccessor.NextSeam
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourFrames

/-! Execution of the fixed original N76 phase table for width-four seams.
The selected ports are actual normalization exits, never free inputs. -/
namespace N76Construction.WidthFour

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

def frameWindow (f : Frame) (Q : List Nat) : List Nat :=
  let lo := norm 10 Q f.lowIn
  let hi := norm 10 Q.reverse f.highIn
  List.zipWith (· + ·)
    (lo.1 ++ if lo.2 = 0 then f.lowHead0 else f.lowHead1)
    ((if hi.2 = 0 then f.highLeft0 else f.highLeft1) ++
      (hi.1.reverse ++ if lo.2 = 0 then f.highRight0 else f.highRight1))

def frameGuard (f : Frame) (Q : List Nat) : Prop :=
  Q.length = 4 ∧ (∀ v ∈ Q, v ≤ 18) ∧
    (if (norm 10 Q.reverse f.highIn).2 = 0 then f.prefix0 else f.prefix1) = true ∧
    (frameWindow f Q).take f.move = f.targetLeft ∧
    (frameWindow f Q).drop (f.move + Q.length) = f.targetRight ∧
    (if (norm 10 Q f.lowIn).2 = 0 then f.suffix0 else f.suffix1) = true

instance (f : Frame) (Q : List Nat) : Decidable (frameGuard f Q) := by
  unfold frameGuard
  infer_instance

def frameCrop (f : Frame) (Q : List Nat) : List Nat :=
  ((frameWindow f Q).drop f.move).take Q.length

def frameSuccessor (f : Frame) (Q : List Nat) : Option (List Nat) :=
  if frameGuard f Q then some (frameCrop f Q) else none

private theorem actual_window (t : Nat) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    frameWindow (actualFrame t) Q = middleWindow t Q := by
  have hlo := seamLow_exit_le t Q hQ
  have hhi := seamHigh_exit_le t Q hQ
  have hl : (seamLow t Q).2 = 0 ∨ (seamLow t Q).2 = 1 := by omega
  have hh : (seamHigh t Q).2 = 0 ∨ (seamHigh t Q).2 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh
  all_goals
    simp only [seamLow, seamHigh] at hl hh
    simp only [frameWindow, actualFrame, middleWindow, middleOut,
      seamLow, seamHigh, hl, hh, Nat.one_ne_zero, ite_true, ite_false]

private theorem actual_guard (t : Nat) (Q : List Nat) :
    frameGuard (actualFrame t) Q ↔ Q.length = 4 ∧ seamGuards t Q := by
  by_cases hQ : ∀ v ∈ Q, v ≤ 18
  · have hw := actual_window t Q hQ
    have hlo := seamLow_exit_le t Q hQ
    have hhi := seamHigh_exit_le t Q hQ
    have hl : (seamLow t Q).2 = 0 ∨ (seamLow t Q).2 = 1 := by omega
    have hh : (seamHigh t Q).2 = 0 ∨ (seamHigh t Q).2 = 1 := by omega
    rcases hl with hl | hl <;> rcases hh with hh | hh
    all_goals
      simp only [seamLow, seamHigh] at hl hh
      unfold frameGuard
      rw [hw]
      simp only [actualFrame, seamGuards, seamLow, seamHigh,
        hl, hh, Nat.one_ne_zero, ite_true, ite_false, decide_eq_true_eq]
  · constructor
    · intro h
      exact False.elim (hQ h.2.1)
    · intro h
      exact False.elim (hQ h.2.1)

private theorem actual_crop (t : Nat) (Q : List Nat)
    (hQ : ∀ v ∈ Q, v ≤ 18) :
    frameCrop (actualFrame t) Q = nextSeam t Q := by
  unfold frameCrop
  rw [actual_window t Q hQ]
  rfl

private theorem frameSuccessor_eq_some (f : Frame) (Q Z : List Nat) :
    frameSuccessor f Q = some Z ↔ frameGuard f Q ∧ frameCrop f Q = Z := by
  unfold frameSuccessor
  split <;> simp_all

theorem actual_successor_iff (t : Nat) (ht : t < 76) (Q Z : List Nat) :
    frameSuccessor (actualFrame t) Q = some Z ↔
      Q.length = 4 ∧ mwedgeOK 10 (localEdge t Q Z) = true := by
  rw [frameSuccessor_eq_some, actual_guard]
  constructor
  · rintro ⟨⟨hw, hg⟩, hz⟩
    refine ⟨hw, (accepted_iff_nextSeam t (by omega) Q Z).mpr ⟨hg, ?_⟩⟩
    rw [actual_crop t Q hg.1] at hz
    exact hz.symm
  · rintro ⟨hw, he⟩
    obtain ⟨hg, hz⟩ := (accepted_iff_nextSeam t (by omega) Q Z).mp he
    exact ⟨⟨hw, hg⟩, (actual_crop t Q hg.1).trans hz.symm⟩

def successor (t : Nat) (Q : List Nat) : Option (List Nat) :=
  frameSuccessor (frames.getD t (actualFrame 0)) Q

theorem successor_iff (t : Nat) (ht : t < 76) (Q Z : List Nat) :
    successor t Q = some Z ↔
      Q.length = 4 ∧ mwedgeOK 10 (localEdge t Q Z) = true := by
  unfold successor
  rw [← frames_checked ⟨t, ht⟩]
  exact actual_successor_iff t ht Q Z

def execute : Nat → Nat → List Nat → Option (List Nat)
  | _, 0, Q => some Q
  | t, n + 1, Q =>
    match successor t Q with
    | none => none
    | some Z => execute (t + 1) n Z

theorem execute_follows (n : Nat) : ∀ (t : Nat), t + n ≤ 76 →
    ∀ Q : Nat → List Nat,
    (∀ i, t ≤ i → i < t + n → (Q i).length = 4) →
    (∀ i, t ≤ i → i < t + n →
      mwedgeOK 10 (localEdge i (Q i) (Q (i + 1))) = true) →
    execute t n (Q t) = some (Q (t + n)) := by
  induction n with
  | zero => intro t ht Q hw he; simp only [execute, Nat.add_zero]
  | succ n ih =>
    intro t ht Q hw he
    have hs : successor t (Q t) = some (Q (t + 1)) :=
      (successor_iff t (by omega) (Q t) (Q (t + 1))).mpr
        ⟨hw t (by omega) (by omega), he t (by omega) (by omega)⟩
    simp only [execute, hs]
    have hr := ih (t + 1) (by omega) Q
      (fun i hi hi' => hw i (by omega) (by omega))
      (fun i hi hi' => he i (by omega) (by omega))
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using hr

/-- Only the seven original physical edges are assumed. The remaining
source widths are consequences of their actual acceptance. -/
theorem seven_steps_execute (Q : Nat → List Nat) (hw : (Q 0).length = 4)
    (hE : ∀ t, t < 7 →
      mwedgeOK 10 (localEdge t (Q t) (Q (t + 1))) = true) :
    execute 0 7 (Q 0) = some (Q 7) := by
  have hwidth : ∀ i, i ≤ 7 → (Q i).length = 4 := by
    intro i
    induction i with
    | zero => intro hi; exact hw
    | succ i ih =>
      intro hi
      have he := accepted_width_eq i (by omega) (Q i) (Q (i + 1))
        (hE i (by omega))
      exact he.trans (ih (by omega))
  simpa only [Nat.zero_add] using execute_follows 7 0 (by decide) Q
    (fun i hi hi' => hwidth i (by omega))
    (fun i hi hi' => hE i (by omega))

end N76Construction.WidthFour

#print axioms N76Construction.WidthFour.actual_successor_iff
#print axioms N76Construction.WidthFour.successor_iff
#print axioms N76Construction.WidthFour.execute_follows
#print axioms N76Construction.WidthFour.seven_steps_execute
