import P196.Boundaries.Seam152.CarrySeparation.SevenFrameLiteralBridge
import P196.Boundaries.Seam152.CarrySeparation.RenewalPrefixBarrier
import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourFrames
import P196.Boundaries.Seam76.CycleLift.VariableAcceptance

/-! Exact interface between the recovered literal-frame proofs and the
published original N76 MovingWall checker. The original arbitrary-width
window equivalence is imported from N76CycleLift.VariableAcceptance.
The normalization comparison identifies the existing recursive definitions;
no new carry arithmetic or alternative edge checker is asserted.
The literal table is imported, including its kernel-checked identity.
This adapter supplies no returned seam or all-time decimal instance. -/
namespace N76LiteralBridge

open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift N76AssemblyMod11

set_option Elab.async false

/-- Fieldwise identification of the existing public and private frame types. -/
def ofPublic (f : N76Construction.WidthFour.Frame) :
    N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  { lowIn := f.lowIn
    highIn := f.highIn
    move := f.move
    lowHead0 := f.lowHead0
    highLeft0 := f.highLeft0
    highRight0 := f.highRight0
    prefix0 := f.prefix0
    suffix0 := f.suffix0
    lowHead1 := f.lowHead1
    highLeft1 := f.highLeft1
    highRight1 := f.highRight1
    prefix1 := f.prefix1
    suffix1 := f.suffix1
    targetLeft := f.targetLeft
    targetRight := f.targetRight }

/-- The recovered digits and exit are exactly the original normalizer. -/
theorem norm_eq (Q : List Nat) (c : Nat) :
    Agent120.Neutral.norm 10 Q c = (digits Q c, exitCarry Q c) := by
  induction Q generalizing c with
  | nil => rfl
  | cons a Q ih =>
    simp only [Agent120.Neutral.norm, digits, exitCarry, ih]

/-- Both branch selectors are the actual normalization exits of one source. -/
theorem actual_accept_iff_window (t : Nat) (Q Z : List Nat) (hQ : bounded Q) :
    Accept (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z ↔
      windowCondition t Q Z := by
  have hlo := seamLow_exit_le t Q hQ
  have hhi := seamHigh_exit_le t Q hQ
  simp only [seamLow, seamHigh, norm_eq] at hlo hhi
  have hl : exitCarry Q (lowInlet t) = 0 ∨
      exitCarry Q (lowInlet t) = 1 := by omega
  have hh : exitCarry Q.reverse (highInlet t 0) = 0 ∨
      exitCarry Q.reverse (highInlet t 0) = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh
  all_goals
    simp only [Accept, hQ, true_and, frameWindow, ofPublic,
      N76Construction.WidthFour.actualFrame, window, windowCondition,
      seamLow, seamHigh, norm_eq, hl, hh, Nat.one_ne_zero, ite_true, ite_false,
      decide_eq_true_eq, middleOut, targetMiddle, List.append_assoc]

/-- Exact original acceptance at every supported phase, with no prescribed
source or target width, nonemptiness, or independently supplied carry. -/
theorem actual_accept_iff_original (t : Nat) (ht : t < 456) (Q Z : List Nat) :
    Accept (ofPublic (N76Construction.WidthFour.actualFrame t)) Q Z ↔
      mwedgeOK 10 (localEdge t Q Z) = true := by
  constructor
  · intro h
    exact (localEdge_iff_window_variable t ht Q Z h.1).mpr
      ((actual_accept_iff_window t Q Z h.1).mp h)
  · intro h
    have hQ : bounded Q := by
      intro v hv
      have hb := (mwedgeOK_sound h).1.boundJ
      apply hb v
      change v ∈ junction (pieces t) Q
      simp only [junction, List.mem_append]
      exact Or.inl (Or.inr hv)
    exact (actual_accept_iff_window t Q Z hQ).mpr
      ((localEdge_iff_window_variable t ht Q Z hQ).mp h)

def tableFrame (t : Nat) :
    N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ofPublic (N76Construction.WidthFour.frames.getD t
    (N76Construction.WidthFour.actualFrame 0))

/-- The pre-existing complete literal table is tied to the original checker. -/
theorem table_accept_iff_original (t : Nat) (ht : t < 76) (Q Z : List Nat) :
    Accept (tableFrame t) Q Z ↔ mwedgeOK 10 (localEdge t Q Z) = true := by
  unfold tableFrame
  rw [← N76Construction.WidthFour.frames_checked ⟨t, ht⟩]
  exact actual_accept_iff_original t (by omega) Q Z

theorem frame0_eq : tableFrame 0 = f0 := rfl
theorem frame1_eq : tableFrame 1 = f1 := rfl
theorem frame2_eq : tableFrame 2 = f2 := rfl
theorem frame3_eq : tableFrame 3 = f3 := rfl
theorem frame4_eq : tableFrame 4 = f4 := rfl
theorem frame5_eq : tableFrame 5 = f5 := rfl
theorem frame6_eq : tableFrame 6 = f6 := rfl
theorem frame7_eq : tableFrame 7 = f7 := rfl
theorem frame8_eq : tableFrame 8 = f8 := rfl
/-- The existing private proofs reuse f1 at phases nine and eleven. -/
theorem frame9_eq : tableFrame 9 = f1 := rfl
theorem frame10_eq : tableFrame 10 = f10 := rfl
theorem frame11_eq : tableFrame 11 = f1 := rfl
theorem frame12_eq : tableFrame 12 = RenewalPrefixBarrier.f12 := rfl
theorem frame13_eq : tableFrame 13 = RenewalPrefixBarrier.f13 := rfl
theorem frame14_eq : tableFrame 14 = RenewalPrefixBarrier.f14 := rfl
theorem frame15_eq : tableFrame 15 = RenewalPrefixBarrier.f15 := rfl

theorem accept0_iff_original (Q Z : List Nat) :
    Accept f0 Q Z ↔ mwedgeOK 10 (localEdge 0 Q Z) = true := by
  simpa only [frame0_eq] using table_accept_iff_original 0 (by decide) Q Z

theorem accept1_iff_original (Q Z : List Nat) :
    Accept f1 Q Z ↔ mwedgeOK 10 (localEdge 1 Q Z) = true := by
  simpa only [frame1_eq] using table_accept_iff_original 1 (by decide) Q Z

theorem accept2_iff_original (Q Z : List Nat) :
    Accept f2 Q Z ↔ mwedgeOK 10 (localEdge 2 Q Z) = true := by
  simpa only [frame2_eq] using table_accept_iff_original 2 (by decide) Q Z

theorem accept3_iff_original (Q Z : List Nat) :
    Accept f3 Q Z ↔ mwedgeOK 10 (localEdge 3 Q Z) = true := by
  simpa only [frame3_eq] using table_accept_iff_original 3 (by decide) Q Z

theorem accept4_iff_original (Q Z : List Nat) :
    Accept f4 Q Z ↔ mwedgeOK 10 (localEdge 4 Q Z) = true := by
  simpa only [frame4_eq] using table_accept_iff_original 4 (by decide) Q Z

theorem accept5_iff_original (Q Z : List Nat) :
    Accept f5 Q Z ↔ mwedgeOK 10 (localEdge 5 Q Z) = true := by
  simpa only [frame5_eq] using table_accept_iff_original 5 (by decide) Q Z

theorem accept6_iff_original (Q Z : List Nat) :
    Accept f6 Q Z ↔ mwedgeOK 10 (localEdge 6 Q Z) = true := by
  simpa only [frame6_eq] using table_accept_iff_original 6 (by decide) Q Z

theorem accept7_iff_original (Q Z : List Nat) :
    Accept f7 Q Z ↔ mwedgeOK 10 (localEdge 7 Q Z) = true := by
  simpa only [frame7_eq] using table_accept_iff_original 7 (by decide) Q Z

theorem accept8_iff_original (Q Z : List Nat) :
    Accept f8 Q Z ↔ mwedgeOK 10 (localEdge 8 Q Z) = true := by
  simpa only [frame8_eq] using table_accept_iff_original 8 (by decide) Q Z

theorem accept9_iff_original (Q Z : List Nat) :
    Accept f1 Q Z ↔ mwedgeOK 10 (localEdge 9 Q Z) = true := by
  simpa only [frame9_eq] using table_accept_iff_original 9 (by decide) Q Z

theorem accept10_iff_original (Q Z : List Nat) :
    Accept f10 Q Z ↔ mwedgeOK 10 (localEdge 10 Q Z) = true := by
  simpa only [frame10_eq] using table_accept_iff_original 10 (by decide) Q Z

theorem accept11_iff_original (Q Z : List Nat) :
    Accept f1 Q Z ↔ mwedgeOK 10 (localEdge 11 Q Z) = true := by
  simpa only [frame11_eq] using table_accept_iff_original 11 (by decide) Q Z

theorem accept12_iff_original (Q Z : List Nat) :
    Accept RenewalPrefixBarrier.f12 Q Z ↔ mwedgeOK 10 (localEdge 12 Q Z) = true := by
  simpa only [frame12_eq] using table_accept_iff_original 12 (by decide) Q Z

theorem accept13_iff_original (Q Z : List Nat) :
    Accept RenewalPrefixBarrier.f13 Q Z ↔ mwedgeOK 10 (localEdge 13 Q Z) = true := by
  simpa only [frame13_eq] using table_accept_iff_original 13 (by decide) Q Z

theorem accept14_iff_original (Q Z : List Nat) :
    Accept RenewalPrefixBarrier.f14 Q Z ↔ mwedgeOK 10 (localEdge 14 Q Z) = true := by
  simpa only [frame14_eq] using table_accept_iff_original 14 (by decide) Q Z

theorem accept15_iff_original (Q Z : List Nat) :
    Accept RenewalPrefixBarrier.f15 Q Z ↔ mwedgeOK 10 (localEdge 15 Q Z) = true := by
  simpa only [frame15_eq] using table_accept_iff_original 15 (by decide) Q Z

/-- The existing exact seven-column product is equivalent to seven complete
original edge checks on the same words, at every source width. -/
theorem seven_original_iff_complete (A B C D E F G H : List Nat) :
    (mwedgeOK 10 (localEdge 0 A B) = true ∧
      mwedgeOK 10 (localEdge 1 B C) = true ∧
      mwedgeOK 10 (localEdge 2 C D) = true ∧
      mwedgeOK 10 (localEdge 3 D E) = true ∧
      mwedgeOK 10 (localEdge 4 E F) = true ∧
      mwedgeOK 10 (localEdge 5 F G) = true ∧
      mwedgeOK 10 (localEdge 6 G H) = true) ↔
    ∃ a c e j : Nat, a ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧ j ≤ 1 ∧
      Complete7 (initial7 a c e j) A B C D E F G H := by
  rw [← accept0_iff_original, ← accept1_iff_original,
    ← accept2_iff_original, ← accept3_iff_original,
    ← accept4_iff_original, ← accept5_iff_original, ← accept6_iff_original]
  exact seven_literal_iff A B C D E F G H

end N76LiteralBridge

#print axioms N76LiteralBridge.norm_eq
#print axioms N76LiteralBridge.actual_accept_iff_window
#print axioms N76LiteralBridge.actual_accept_iff_original
#print axioms N76LiteralBridge.table_accept_iff_original
#print axioms N76LiteralBridge.frame0_eq
#print axioms N76LiteralBridge.frame1_eq
#print axioms N76LiteralBridge.frame2_eq
#print axioms N76LiteralBridge.frame3_eq
#print axioms N76LiteralBridge.frame4_eq
#print axioms N76LiteralBridge.frame5_eq
#print axioms N76LiteralBridge.frame6_eq
#print axioms N76LiteralBridge.frame7_eq
#print axioms N76LiteralBridge.frame8_eq
#print axioms N76LiteralBridge.frame9_eq
#print axioms N76LiteralBridge.frame10_eq
#print axioms N76LiteralBridge.frame11_eq
#print axioms N76LiteralBridge.frame12_eq
#print axioms N76LiteralBridge.frame13_eq
#print axioms N76LiteralBridge.frame14_eq
#print axioms N76LiteralBridge.frame15_eq
#print axioms N76LiteralBridge.accept0_iff_original
#print axioms N76LiteralBridge.accept1_iff_original
#print axioms N76LiteralBridge.accept2_iff_original
#print axioms N76LiteralBridge.accept3_iff_original
#print axioms N76LiteralBridge.accept4_iff_original
#print axioms N76LiteralBridge.accept5_iff_original
#print axioms N76LiteralBridge.accept6_iff_original
#print axioms N76LiteralBridge.accept7_iff_original
#print axioms N76LiteralBridge.accept8_iff_original
#print axioms N76LiteralBridge.accept9_iff_original
#print axioms N76LiteralBridge.accept10_iff_original
#print axioms N76LiteralBridge.accept11_iff_original
#print axioms N76LiteralBridge.accept12_iff_original
#print axioms N76LiteralBridge.accept13_iff_original
#print axioms N76LiteralBridge.accept14_iff_original
#print axioms N76LiteralBridge.accept15_iff_original
#print axioms N76LiteralBridge.seven_original_iff_complete
