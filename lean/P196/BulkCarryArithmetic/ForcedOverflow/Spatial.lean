import P196.BulkCarryArithmetic.ForcedOverflow.Lifting

/-! Exact spatial periods of the actual integer-indexed coefficient lifts. -/

namespace PaperForcedOverflow

open PaperBulkFixedPoints PaperBulkExamples PaperAffineDynamics

def RowSpatial (p : Nat) (q : Row) : Prop :=
  ∀ s : Nat, 0 < s → s < p → ¬ ∀ i : Int, q (i + (s : Int)) = q i

theorem residue3_rotate (x : State3) :
    residueRow3 (rotate3 x) = fun i => residueRow3 x (i + 1) := by
  unfold residueRow3 rotate3
  rw [digits3_code]
  funext i
  have hi := index_lt 3 (by decide) i
  have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
  rcases hc with hc | hc | hc <;>
    simp [row, digits3, index_next 3 (by decide), hc, d0, d1, d2]

theorem residue4_rotate (x : State4) :
    residueRow4 (rotate4 x) = fun i => residueRow4 x (i + 1) := by
  unfold residueRow4 rotate4
  rw [digits4_code]
  funext i
  have hi := index_lt 4 (by decide) i
  have hc : index 4 i = 0 ∨ index 4 i = 1 ∨ index 4 i = 2 ∨ index 4 i = 3 := by omega
  rcases hc with hc | hc | hc | hc <;>
    simp [row, digits4, index_next 4 (by decide), hc, d0, d1, d2, d3]

theorem coefficient3_rotate (x : State3) :
    coefficientRow3 (rotate3 x) = fun i => coefficientRow3 x (i + 1) := by
  rw [coefficientRow3_adjacent, residue3_rotate, coefficientRow3_adjacent]
  funext i
  simp only [Int.sub_add_cancel, Int.add_sub_cancel]

theorem coefficient4_rotate (x : State4) :
    coefficientRow4 (rotate4 x) = fun i => coefficientRow4 x (i + 1) := by
  rw [coefficientRow4_adjacent, residue4_rotate, coefficientRow4_adjacent]
  funext i
  simp only [Int.sub_add_cancel, Int.add_sub_cancel]

theorem coefficient3_rotate_iter (x : State3) (s : Nat) :
    coefficientRow3 (iter rotate3 x s) = fun i => coefficientRow3 x (i + (s : Int)) := by
  induction s with
  | zero => funext i; simp [iter]
  | succ s ih =>
    change coefficientRow3 (rotate3 (iter rotate3 x s)) = _
    rw [coefficient3_rotate, ih]
    funext i
    have he : i + 1 + (s : Int) = i + ((s + 1 : Nat) : Int) := by omega
    exact congrArg (coefficientRow3 x) he

theorem coefficient4_rotate_iter (x : State4) (s : Nat) :
    coefficientRow4 (iter rotate4 x s) = fun i => coefficientRow4 x (i + (s : Int)) := by
  induction s with
  | zero => funext i; simp [iter]
  | succ s ih =>
    change coefficientRow4 (rotate4 (iter rotate4 x s)) = _
    rw [coefficient4_rotate, ih]
    funext i
    have he : i + 1 + (s : Int) = i + ((s + 1 : Nat) : Int) := by omega
    exact congrArg (coefficientRow4 x) he

theorem alternating_rotate (x : State4) (hx : AlternatingZero x) : AlternatingZero (rotate4 x) := by
  obtain ⟨h0, h1, h2, h3⟩ := code4_digits (d1 x) (d2 x) (d3 x) (d0 x)
  change d0 (rotate4 x) = d1 x % 9 at h0
  change d1 (rotate4 x) = d2 x % 9 at h1
  change d2 (rotate4 x) = d3 x % 9 at h2
  change d3 (rotate4 x) = d0 x % 9 at h3
  unfold AlternatingZero
  rw [h0, h1, h2, h3]
  unfold AlternatingZero at hx
  simp only [d0, d1, d2, d3, Nat.mod_mod] at hx ⊢
  omega

theorem alternating_rotate_iter (x : State4) (hx : AlternatingZero x) (s : Nat) :
    AlternatingZero (iter rotate4 x s) := by
  induction s with
  | zero => exact hx
  | succ s ih => exact alternating_rotate _ ih

theorem coefficient3_spatial_iff (x : State3) : RowSpatial 3 (coefficientRow3 x) ↔ Spatial3 x := by
  constructor
  · intro hr s hs he
    apply hr s.val hs s.isLt
    intro i
    have h := congrFun (coefficient3_rotate_iter x s.val) i
    rw [he] at h
    exact h.symm
  · intro hx s hs hsp he
    apply hx ⟨s, hsp⟩ hs
    apply coefficient3_injective
    rw [coefficient3_rotate_iter]
    funext i
    exact he i

theorem coefficient4_spatial_iff (x : State4) (hx : AlternatingZero x) :
    RowSpatial 4 (coefficientRow4 x) ↔ Spatial4 x := by
  constructor
  · intro hr s hs he
    apply hr s.val hs s.isLt
    intro i
    have h := congrFun (coefficient4_rotate_iter x s.val) i
    rw [he] at h
    exact h.symm
  · intro hr s hs hsp he
    apply hr ⟨s, hsp⟩ hs
    apply coefficient4_injective _ _ (alternating_rotate_iter x hx s) hx
    rw [coefficient4_rotate_iter]
    funext i
    exact he i

theorem coefficient3_constant_iff (x : State3) :
    (∀ i, coefficientRow3 x i = coefficientRow3 x 0) ↔ Constant3 x := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    change d1 x + d0 x = d0 x + d2 x at h1
    change d2 x + d1 x = d0 x + d2 x at h2
    unfold Constant3
    omega
  · rintro ⟨h0, h1⟩ i
    change (lift3 x).getD (index 3 i) 0 = d0 x + d2 x
    have hi := index_lt 3 (by decide) i
    have hc : index 3 i = 0 ∨ index 3 i = 1 ∨ index 3 i = 2 := by omega
    rcases hc with hc | hc | hc <;>
      simp [lift3, hc, h0, h1]

theorem coefficient4_constant_iff (x : State4) (hx : AlternatingZero x) :
    (∀ i, coefficientRow4 x i = coefficientRow4 x 0) ↔ Constant4 x := by
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    change d1 x + d0 x = d0 x + d3 x at h1
    change d2 x + d1 x = d0 x + d3 x at h2
    change d3 x + d2 x = d0 x + d3 x at h3
    unfold Constant4 AlternatingZero d0 d1 d2 d3 at *
    omega
  · rintro ⟨h0, h1, h2⟩ i
    change (lift4 x).getD (index 4 i) 0 = d0 x + d3 x
    have hi := index_lt 4 (by decide) i
    have hc : index 4 i = 0 ∨ index 4 i = 1 ∨ index 4 i = 2 ∨ index 4 i = 3 := by omega
    rcases hc with hc | hc | hc | hc <;>
      simp [lift4, hc, h0, h1, h2]

#print axioms coefficient3_spatial_iff
#print axioms coefficient4_spatial_iff
#print axioms coefficient3_constant_iff
#print axioms coefficient4_constant_iff

end PaperForcedOverflow
