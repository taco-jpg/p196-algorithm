import P196.N76LiteralBridge.PeriodicAdapter
import P196.N76DeterministicSuccessor.NextSeam

/-! Representation adapter for the recovered boundary_core.step slicing.
The existing normalization, literal table, original checker, guarded successor,
and genuine 228-edge closure theorems are reused. This module supplies no
candidate, search outcome, or entry of the decimal orbit starting at 196. -/
namespace N76LiteralBridge.CroppedStep

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift

set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The source-to-target border slice, including the right zero-trim case. -/
def crop (f : Frame) (Q : List Nat) : List Nat :=
  let W := frameWindow f Q
  (W.drop f.targetLeft.length).take
    (W.length - f.targetRight.length - f.targetLeft.length)

/-- The actual source and both original border guards remain required. -/
def guards (f : Frame) (Q : List Nat) : Prop :=
  bounded Q ∧
    (if N152CarrySeparation.exitCarry Q.reverse f.highIn = 0
      then f.prefix0 else f.prefix1) = true ∧
    (frameWindow f Q).take f.targetLeft.length = f.targetLeft ∧
    (frameWindow f Q).drop
      ((frameWindow f Q).length - f.targetRight.length) = f.targetRight ∧
    (if N152CarrySeparation.exitCarry Q f.lowIn = 0
      then f.suffix0 else f.suffix1) = true

instance (f : Frame) (Q : List Nat) : Decidable (guards f Q) := by
  unfold guards bounded
  infer_instance

def successor (f : Frame) (Q : List Nat) : Option (List Nat) :=
  if guards f Q then some (crop f Q) else none

private theorem split_at_checked_borders (W L R : List Nat)
    (hl : W.take L.length = L)
    (hr : W.drop (W.length - R.length) = R)
    (hs : L.length + R.length ≤ W.length) :
    W = L ++ ((W.drop L.length).take
      (W.length - R.length - L.length) ++ R) := by
  have hc : L.length + (W.length - R.length - L.length) =
      W.length - R.length := by omega
  have ht : (W.drop L.length).drop
      (W.length - R.length - L.length) = R := by
    rw [List.drop_drop, hc]
    exact hr
  calc
    W = W.take L.length ++ W.drop L.length := (List.take_append_drop _ _).symm
    _ = L ++ ((W.drop L.length).take
        (W.length - R.length - L.length) ++ R) := by
      rw [hl]
      have hsplit := List.take_append_drop
        (W.length - R.length - L.length) (W.drop L.length)
      rw [ht] at hsplit
      exact congrArg (fun X => L ++ X) hsplit.symm

private theorem accept_of_guards (f : Frame) (Q : List Nat)
    (hb : f.targetLeft = [] ∨ f.targetRight = [])
    (h : guards f Q) : Accept f Q (crop f Q) := by
  rcases h with ⟨hQ, hp, hl, hr, hs⟩
  have hsize : f.targetLeft.length + f.targetRight.length ≤
      (frameWindow f Q).length := by
    rcases hb with hb | hb
    · have hh := congrArg List.length hr
      simp only [List.length_drop] at hh
      have hz : f.targetLeft.length = 0 := by rw [hb]; rfl
      omega
    · have hh := congrArg List.length hl
      simp only [List.length_take] at hh
      have hz : f.targetRight.length = 0 := by rw [hb]; rfl
      omega
  refine ⟨hQ, hp, ?_, hs⟩
  simpa only [crop, List.append_assoc] using
    (split_at_checked_borders (frameWindow f Q) f.targetLeft f.targetRight
      hl hr hsize)

private theorem guards_and_crop_of_accept (f : Frame) (Q Z : List Nat)
    (h : Accept f Q Z) : guards f Q ∧ crop f Q = Z := by
  rcases h with ⟨hQ, hp, hw, hs⟩
  have hc : (frameWindow f Q).length - f.targetRight.length =
      f.targetLeft.length + Z.length := by
    rw [hw]
    simp only [List.length_append]
    omega
  have hn : (frameWindow f Q).length - f.targetRight.length -
      f.targetLeft.length = Z.length := by omega
  refine ⟨⟨hQ, hp, ?_, ?_, hs⟩, ?_⟩
  · rw [hw, List.append_assoc, List.take_left]
  · rw [hc, hw, List.append_assoc, ← List.drop_drop, List.drop_left,
      List.drop_left]
  · change ((frameWindow f Q).drop f.targetLeft.length).take
      ((frameWindow f Q).length - f.targetRight.length -
        f.targetLeft.length) = Z
    rw [hn, hw, List.append_assoc, List.drop_left, List.take_left]

private theorem successor_iff_accept (f : Frame) (Q Z : List Nat)
    (hb : f.targetLeft = [] ∨ f.targetRight = []) :
    successor f Q = some Z ↔ Accept f Q Z := by
  have he : successor f Q = some Z ↔ guards f Q ∧ crop f Q = Z := by
    unfold successor
    split <;> simp_all
  rw [he]
  constructor
  · rintro ⟨hg, hz⟩
    rw [← hz]
    exact accept_of_guards f Q hb hg
  · exact guards_and_crop_of_accept f Q Z

private theorem table_one_border (t : Nat) (ht : t < 76) :
    (tableFrame t).targetLeft = [] ∨ (tableFrame t).targetRight = [] := by
  unfold tableFrame
  rw [← N76Construction.WidthFour.frames_checked ⟨t, ht⟩]
  change targetLeft t = [] ∨ targetRight t = []
  have hl : (targetLeft t).length = seamMove t := by
    simp only [targetLeft, List.length_drop, seamMove]
  have hm := (border_geometry t (by omega)).seamMove_le_one
  by_cases hz : seamMove t = 0
  · left
    exact List.length_eq_zero_iff.mp (hl.trans hz)
  · right
    have ho : seamMove t = 1 := by omega
    simp only [targetRight, ho, Nat.sub_self, List.take_zero]

/-- Exact literal border slicing is equivalent to the existing original checker. -/
theorem table_successor_iff_original (t : Nat) (ht : t < 76) (Q Z : List Nat) :
    successor (tableFrame t) Q = some Z ↔
      mwedgeOK 10 (localEdge t Q Z) = true :=
  (successor_iff_accept (tableFrame t) Q Z (table_one_border t ht)).trans
    (N76LiteralBridge.table_accept_iff_original t ht Q Z)

/-- Reuse the existing complete guarded successor; no uniqueness is reproved. -/
theorem table_successor_iff_nextSeam (t : Nat) (ht : t < 76) (Q Z : List Nat) :
    successor (tableFrame t) Q = some Z ↔
      N76Construction.seamGuards t Q ∧ Z = N76Construction.nextSeam t Q :=
  (table_successor_iff_original t ht Q Z).trans
    (N76Construction.accepted_iff_nextSeam t (by omega) Q Z)

/-- Three independently indexed laps, including the actual 227-to-0 edge. -/
def Returned228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → successor (tableFrame (t % 76))
    (Q (t % 228)) = some (Q ((t + 1) % 228))

theorem returned228_iff_original (Q : Nat → List Nat) :
    Returned228 Q ↔ N228Construction.First228 Q := by
  rw [← N76LiteralBridge.literal_first228_iff_original Q]
  constructor
  · intro h t ht
    exact (successor_iff_accept (tableFrame (t % 76)) _ _
      (table_one_border (t % 76) (Nat.mod_lt _ (by decide)))).mp (h t ht)
  · intro h t ht
    exact (successor_iff_accept (tableFrame (t % 76)) _ _
      (table_one_border (t % 76) (Nat.mod_lt _ (by decide)))).mpr (h t ht)

#print axioms table_successor_iff_original
#print axioms table_successor_iff_nextSeam
#print axioms returned228_iff_original
end N76LiteralBridge.CroppedStep
