import P196.SeamPeriod76.PhysicalNormalizationBridge.Core

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

def lowDigit (E : MWEdge) (i : Nat) : Nat := (coeff E i + lowCarry E i) % 10
def highDigit (E : MWEdge) (i : Nat) : Nat :=
  (coeff E i + highCarry E (i + 1)) % 10

theorem norm_digit_option (W : List Nat) (e i : Nat) (hi : i < W.length) :
    (norm 10 W e).1[i]? =
      some ((W.getD i 0 + (norm 10 (W.take i) e).2) % 10) := by
  induction W generalizing e i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [norm_cons, List.getElem?_cons_succ, List.take_succ_cons,
        List.getD_cons_succ] using ih ((x + e) / 10) i (by simpa using hi)

theorem lowDigit_option (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    (mwDJ 10 E.B E.U E.J)[i]? = some (lowDigit E i) :=
  norm_digit_option E.J _ i hi

theorem reverse_norm_digit_option (W : List Nat) (e i : Nat) (hi : i < W.length) :
    (norm 10 W.reverse e).1.reverse[i]? =
      some ((W.getD i 0 + (norm 10 (W.drop (i + 1)).reverse e).2) % 10) := by
  have hl : (norm 10 W.reverse e).1.length = W.length := by
    simp only [norm_length, List.length_reverse]
  rw [List.getElem?_reverse (by omega), hl]
  rw [norm_digit_option _ _ _ (by simp only [List.length_reverse]; omega)]
  have he : W.length - 1 - i = W.length - (i + 1) := by omega
  have hc : W.reverse.getD (W.length - 1 - i) 0 = W.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega)]
    rw [show W.length - 1 - (W.length - 1 - i) = i by omega]
  rw [hc, he, ← reverse_drop_eq_take_reverse W (i + 1) (by omega)]

theorem highDigit_option (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    (mwDJb 10 E.B E.U E.J E.V E.C).reverse[i]? = some (highDigit E i) :=
  reverse_norm_digit_option E.J _ i hi

theorem nextJ_digit (E : MWEdge) (i : Nat) (hi : i < E.J.length)
    (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i)
    (hgu : mwGam 10 E.B E.U E.J E.V E.C ≤ E.U.length) :
    (mwNextJ 10 E.B E.U E.J E.V E.C)[E.U.length + i]? =
      some (lowDigit E i + highDigit E (i - mwGam 10 E.B E.U E.J E.V E.C)) := by
  let g := mwGam 10 E.B E.U E.J E.V E.C
  have hYL : (mwYU 10 E.B E.U).length = E.U.length := length_mwYU
  have hX : (mwXUb1 10 E.B E.U E.J E.V E.C).reverse.length = E.U.length := by
    simp only [mwXUb1, List.length_reverse, norm_length]
  have hA : ((mwYUb 10 E.B E.U E.J E.V E.C).take g).reverse.length = g := by
    simp only [List.length_reverse, List.length_take, length_mwYUb]
    exact Nat.min_eq_left hgu
  have hi' : i - g < E.J.length := by omega
  have hlo : (mwYU 10 E.B E.U ++ mwMlo 10 E.B E.U E.J E.V)[E.U.length + i]? =
      some (lowDigit E i) := by
    unfold mwMlo
    rw [List.getElem?_append_right (by omega), hYL, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp only [mwDJ, norm_length]; exact hi)]
    exact lowDigit_option E i hi
  have hhi : (((mwYUb 10 E.B E.U E.J E.V E.C).take g).reverse ++
      ((mwMhi 10 E.B E.U E.J E.V E.C).reverse ++
       ((mwYVb 10 E.B E.U E.J E.V E.C).drop g).reverse))[E.U.length + i]? =
      some (highDigit E (i - g)) := by
    unfold mwMhi
    rw [List.reverse_append, List.append_assoc]
    rw [List.getElem?_append_right (by omega), hA]
    rw [List.getElem?_append_right (by omega), hX]
    rw [show E.U.length + i - g - E.U.length = i - g by omega]
    rw [List.getElem?_append_left (by simp only [List.length_reverse, mwDJb, norm_length]; exact hi')]
    exact highDigit_option E (i - g) hi'
  unfold mwNextJ
  rw [List.getElem?_zipWith, hlo, hhi]

/-- A genuine checked edge supplies the local physical recurrence whenever
its single outer-band trim aligns the two junction origins. -/
theorem checked_nextJ_digit {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (i : Nat) (hi : i < E.J.length) (hi2 : i < E.J2.length)
    (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i) :
    E.J2.getD i 0 = lowDigit E i +
      highDigit E (i - mwGam 10 E.B E.U E.J E.V E.C) := by
  have hh := (mwedgeOK_sound h).1
  have hpos : 0 < E.U.length := List.length_pos_iff.mpr hh.neU
  have hgu : mwGam 10 E.B E.U E.J E.V E.C ≤ E.U.length := by
    have := hh.gam_le; omega
  have hr := nextJ_digit E i hi hgi hgu
  have he := (mwedgeOK_sound h).2.2.2.2.2.1
  rw [he, hp] at hr
  simp only [rp, List.append_nil] at hr
  rw [List.getElem?_append_right (by omega), hU, Nat.add_sub_cancel_left] at hr
  rw [List.getElem?_append_left hi2] at hr
  exact congrArg (fun z => z.getD 0) hr

end N76PhysicalBridge
