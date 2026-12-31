import P196.OriginalArithmeticGuard.CollaredNine

/-!
The exact paired-head obstruction to a flat first-image replacement.
The two head-one even caps remain possible growing images; this file only
excludes Ready flat predecessors with the same full original image.
-/
namespace P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard.CollaredNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem initial_flat_emit_lower (q : Nat) (t : State)
    (ht : Transition (initial 0) q t) :
    2 ≤ emit (initial 0) q t.high := by
  have hpos : 0 < q := ht.2.1 rfl
  have hd := ht.2.2.2.1
  change (q + t.high) / 10 = 0 at hd
  change 2 ≤ (q + 0) % 10 + (q + t.high) % 10
  omega

theorem flat_next_head_lower (L : Nat) (q : Nat → Nat)
    (ha : Admissible L q) (hL : 2 ≤ L) (hF : carry q L = 0) :
    2 ≤ nextColumns q L 0 := by
  have hi : 0 < L / 2 := by omega
  have ht := actual_transition L q ha 0 hi
  rw [actual_initial L q ha, hF] at ht
  have he := actual_emit L q ha 0 hi
  rw [actual_initial L q ha, hF] at he
  rw [← he]
  exact initial_flat_emit_lower (q 0) _ ht

/-- Nonempty output pairs supply the required width internally. -/
theorem ready_flat_pair_head_lower (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (hF : carry (columns w) (width w) = 0)
    (hpairs : (stepWord w).pairs ≠ []) :
    2 ≤ (stepWord w).pairs.getD 0 0 := by
  have hlen : (stepWord w).pairs.length = width w / 2 := by
    simp only [stepWord, foldPrefix, nextWidth, hF, if_pos rfl,
      if_true, List.length_ofFn]
  have hp : 0 < (stepWord w).pairs.length := by
    cases hx : (stepWord w).pairs with
    | nil => exact False.elim (hpairs hx)
    | cons x xs =>
        simp only [hx, List.length_cons]
        omega
  have hL : 2 ≤ width w := by
    rw [hlen] at hp
    omega
  have hv := flat_next_head_lower (width w) (columns w)
    (ready_admissible hr) hL hF
  have hhead : (stepWord w).pairs.getD 0 0 =
      nextColumns (columns w) (width w) 0 := by
    have hwidth : nextWidth (columns w) (width w) = width w := by
      simp only [nextWidth, hF, if_pos rfl, if_true]
    change (List.ofFn (fun i : Fin
      (nextWidth (columns w) (width w) / 2) =>
      nextColumns (columns w) (width w) i.val)).getD 0 0 = _
    rw [hwidth]
    have hi : 0 < (List.ofFn (fun i : Fin (width w / 2) =>
        nextColumns (columns w) (width w) i.val)).length := by
      simp only [List.length_ofFn]
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    simp only [List.getElem_ofFn, Option.getD_some]
  rw [hhead]
  exact hv

theorem ready_pair_head_one_growing (w : Agent107.FoldedTransducer.Word)
    (hr : Ready w) (hhead : (stepWord w).pairs.getD 0 0 = 1) :
    carry (columns w) (width w) = 1 := by
  have ha := ready_admissible hr
  have hb := carry_bounded (columns w) (width w)
    ha.2.2.1 (width w) (Nat.le_refl _)
  by_cases hF : carry (columns w) (width w) = 0
  · have hpairs : (stepWord w).pairs ≠ [] := by
      intro hx
      rw [hx] at hhead
      change (0 : Nat) = 1 at hhead
      omega
    have hl := ready_flat_pair_head_lower w hr hF hpairs
    rw [hhead] at hl
    omega
  · omega

/-- Every Ready alternative in this exact first-image fibre grows. -/
theorem same_pair_head_one_growing
    (w z : Agent107.FoldedTransducer.Word) (hr : Ready z)
    (himage : stepWord z = stepWord w)
    (hhead : (stepWord w).pairs.getD 0 0 = 1) :
    carry (columns z) (width z) = 1 := by
  apply ready_pair_head_one_growing z hr
  rw [himage]
  exact hhead

theorem ready_flat_not_head_one_collar
    (w : Agent107.FoldedTransducer.Word) (hr : Ready w)
    (hF : carry (columns w) (width w) = 0) (b c n : Nat) :
    stepWord w ≠ collarWord 1 b c n := by
  intro himage
  have hh : (stepWord w).pairs.getD 0 0 = 1 := by
    rw [himage] <;> rfl
  have hg := ready_pair_head_one_growing w hr hh
  omega

theorem even_caps_force_growing
    (w : Agent107.FoldedTransducer.Word) (hr : Ready w) (k : Nat)
    (himage : stepWord w = collarWord 1 7 12 (2 * k) ∨
      stepWord w = collarWord 1 8 14 (2 * k)) :
    carry (columns w) (width w) = 1 := by
  apply ready_pair_head_one_growing w hr
  rcases himage with h | h <;> rw [h] <;> rfl

#print axioms initial_flat_emit_lower
#print axioms flat_next_head_lower
#print axioms ready_flat_pair_head_lower
#print axioms ready_pair_head_one_growing
#print axioms same_pair_head_one_growing
#print axioms ready_flat_not_head_one_collar
#print axioms even_caps_force_growing

end P196.OriginalArithmeticGuard.OriginalFlatHeadBoundary
