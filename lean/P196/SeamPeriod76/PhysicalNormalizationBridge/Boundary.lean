import P196.SeamPeriod76.PhysicalNormalizationBridge.Physical

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

/-- The first inner-band digit is needed when the target junction grows
past the old junction. This is an actual normalization emission. -/
theorem checked_boundary_tail_digit {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (hg : mwGam 10 E.B E.U E.J E.V E.C = 1)
    (hj : 0 < E.J.length) :
    (E.J2 ++ rp E.V2 E.pJR).getD E.J.length 0 =
      (E.V.getD 0 0 + lowCarry E E.J.length) % 10 + highDigit E (E.J.length - 1) := by
  have hh := (mwedgeOK_sound h).1
  have hup : 0 < E.U.length := List.length_pos_iff.mpr hh.neU
  have hYL : (mwYU 10 E.B E.U).length = E.U.length := length_mwYU
  have hX : (mwXUb1 10 E.B E.U E.J E.V E.C).reverse.length = E.U.length := by
    simp only [mwXUb1, List.length_reverse, norm_length]
  have hA : ((mwYUb 10 E.B E.U E.J E.V E.C).take 1).reverse.length = 1 := by
    simp only [List.length_reverse, List.length_take, length_mwYUb]
    omega
  have hdj : (mwDJ 10 E.B E.U E.J).length = E.J.length := norm_length 10 E.J _
  have hv : (mwXV1 10 E.B E.U E.J E.V)[0]? =
      some ((E.V.getD 0 0 + lowCarry E E.J.length) % 10) := by
    have he : lowCarry E E.J.length = mweJ 10 E.B E.U E.J := by
      simp only [lowCarry, List.take_length, mweJ]
    rw [he]
    cases hV : E.V with
    | nil => exact False.elim (hh.neV hV)
    | cons v vs => simp only [mwXV1, hV, norm_cons, List.getElem?_cons_zero,
        List.getD_cons_zero]
  have hlo : (mwYU 10 E.B E.U ++ mwMlo 10 E.B E.U E.J E.V)[E.U.length + E.J.length]? =
      some ((E.V.getD 0 0 + lowCarry E E.J.length) % 10) := by
    unfold mwMlo
    rw [List.getElem?_append_right (by omega), hYL, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by omega), hdj, Nat.sub_self]
    exact hv
  have hhi : (((mwYUb 10 E.B E.U E.J E.V E.C).take 1).reverse ++
      ((mwMhi 10 E.B E.U E.J E.V E.C).reverse ++
       ((mwYVb 10 E.B E.U E.J E.V E.C).drop 1).reverse))[E.U.length + E.J.length]? =
      some (highDigit E (E.J.length - 1)) := by
    unfold mwMhi
    rw [List.reverse_append, List.append_assoc]
    rw [List.getElem?_append_right (by omega), hA]
    rw [List.getElem?_append_right (by omega), hX]
    rw [show E.U.length + E.J.length - 1 - E.U.length = E.J.length - 1 by omega]
    rw [List.getElem?_append_left (by simp only [List.length_reverse, mwDJb, norm_length]; omega)]
    exact highDigit_option E (E.J.length - 1) (by omega)
  have hr : (mwNextJ 10 E.B E.U E.J E.V E.C)[E.U.length + E.J.length]? =
      some ((E.V.getD 0 0 + lowCarry E E.J.length) % 10 + highDigit E (E.J.length - 1)) := by
    unfold mwNextJ
    rw [hg, List.getElem?_zipWith, hlo, hhi]
  have he := (mwedgeOK_sound h).2.2.2.2.2.1
  rw [he, hp] at hr
  simp only [rp, List.append_nil] at hr
  rw [List.getElem?_append_right (by omega), hU, Nat.add_sub_cancel_left] at hr
  exact congrArg (fun z => z.getD 0) hr

theorem checked_boundary_digit {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (hg : mwGam 10 E.B E.U E.J E.V E.C = 1)
    (hj : 0 < E.J.length) (hj2 : E.J.length < E.J2.length) :
    E.J2.getD E.J.length 0 =
      (E.V.getD 0 0 + lowCarry E E.J.length) % 10 + highDigit E (E.J.length - 1) := by
  have hh := checked_boundary_tail_digit h hp hU hg hj
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj2] using hh

/-- Continue the actual forward normalization into the first inner copy.
This is needed for four original carry IDs just beyond the junction. -/
def extendedLowCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 ((E.J ++ E.V).take i) (mwcU 10 E.B E.U)).2

theorem extendedLowCarry_eq (E : MWEdge) (i : Nat) (hi : i ≤ E.J.length) :
    extendedLowCarry E i = lowCarry E i := by
  unfold extendedLowCarry lowCarry
  rw [List.take_append_of_le_length hi]

theorem extendedLowCarry_first (E : MWEdge) (hv : E.V ≠ []) :
    extendedLowCarry E (E.J.length + 1) =
      (E.V.getD 0 0 + lowCarry E E.J.length) / 10 := by
  cases he : E.V with
  | nil => exact False.elim (hv he)
  | cons v vs =>
    simp only [extendedLowCarry, he, List.take_append, List.take_length,
      Nat.add_sub_cancel_left, List.take_succ_cons, List.take_zero, norm_append,
      norm_cons, norm_nil, lowCarry, List.take_length, List.getD_cons_zero]

private theorem inner_high_checked : ∀ t : Fin 6, ∀ e : Fin 2,
    (norm 10 (innerBands.getD t.val []).reverse e.val).2 =
      (if t.val = 0 ∨ t.val = 2 then 1 else 0) := by decide

def rightInlet (t : Nat) : Nat := if t % 6 = 0 ∨ t % 6 = 2 then 1 else 0

theorem actual_right_inlet (Q : Nat → List Nat) (t : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    mwcVb 10 (edge Q t).B (edge Q t).U (edge Q t).J
      (edge Q t).V (edge Q t).C = rightInlet t := by
  have hh := (mwedgeOK_sound hE).1
  exact inner_high_checked ⟨t % 6, Nat.mod_lt _ (by decide)⟩
    ⟨mweC 10 (edge Q t).B (edge Q t).U (edge Q t).J
      (edge Q t).V (edge Q t).C, by have := hh.eC_le; omega⟩

theorem highCarry_end (Q : Nat → List Nat) (t : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    highCarry (edge Q t) (edge Q t).J.length = rightInlet t := by
  simpa only [highCarry, List.drop_length, List.reverse_nil, norm_nil]
    using actual_right_inlet Q t hE

end N76PhysicalBridge
