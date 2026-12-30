import P196.SeamPeriod76.PhysicalNormalizationBridge.Extended

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

theorem checked_nextJ_tail_digit {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (i : Nat) (hi : i < E.J.length)
    (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i) :
    (E.J2 ++ rp E.V2 E.pJR).getD i 0 = lowDigit E i +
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
  exact congrArg (fun z => z.getD 0) hr

theorem checked_boundary_zero {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (hg : mwGam 10 E.B E.U E.J E.V E.C = 0) :
    (E.J2 ++ rp E.V2 E.pJR).getD E.J.length 0 =
      (E.V.getD 0 0 + lowCarry E E.J.length) % 10 +
      (E.V.getD 0 0 + (norm 10 (E.V.drop 1).reverse
        (mwcVb 10 E.B E.U E.J E.V E.C)).2) % 10 := by
  have hh := (mwedgeOK_sound h).1
  have hvp : 0 < E.V.length := List.length_pos_iff.mpr hh.neV
  have hYL : (mwYU 10 E.B E.U).length = E.U.length := length_mwYU
  have hX : (mwXUb1 10 E.B E.U E.J E.V E.C).reverse.length = E.U.length := by
    simp only [mwXUb1, List.length_reverse, norm_length]
  have hdj : (mwDJ 10 E.B E.U E.J).length = E.J.length := norm_length 10 E.J _
  have hdjb : (mwDJb 10 E.B E.U E.J E.V E.C).reverse.length = E.J.length := by
    simp only [mwDJb, norm_length, List.length_reverse]
  have hv := norm_digit_option E.V (mweJ 10 E.B E.U E.J) 0 hvp
  have hvr := reverse_norm_digit_option E.V (mwcVb 10 E.B E.U E.J E.V E.C) 0 hvp
  have hec : lowCarry E E.J.length = mweJ 10 E.B E.U E.J := by
    simp only [lowCarry, List.take_length, mweJ]
  have hlo : (mwYU 10 E.B E.U ++ mwMlo 10 E.B E.U E.J E.V)[E.U.length + E.J.length]? =
      some ((E.V.getD 0 0 + lowCarry E E.J.length) % 10) := by
    unfold mwMlo
    rw [List.getElem?_append_right (by omega), hYL, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by omega), hdj, Nat.sub_self]
    simpa only [mwXV1, List.take_zero, norm_nil, hec] using hv
  have hhi : ((mwMhi 10 E.B E.U E.J E.V E.C).reverse ++
      (mwYVb 10 E.B E.U E.J E.V E.C).reverse)[E.U.length + E.J.length]? =
      some ((E.V.getD 0 0 + (norm 10 (E.V.drop 1).reverse
        (mwcVb 10 E.B E.U E.J E.V E.C)).2) % 10) := by
    unfold mwMhi
    rw [List.reverse_append, List.append_assoc]
    rw [List.getElem?_append_right (by omega), hX, Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by omega), hdjb, Nat.sub_self]
    exact hvr
  have hr : (mwNextJ 10 E.B E.U E.J E.V E.C)[E.U.length + E.J.length]? =
      some ((E.V.getD 0 0 + lowCarry E E.J.length) % 10 +
      (E.V.getD 0 0 + (norm 10 (E.V.drop 1).reverse
        (mwcVb 10 E.B E.U E.J E.V E.C)).2) % 10) := by
    unfold mwNextJ
    simp only [hg, List.take_zero, List.reverse_nil, List.nil_append, List.drop_zero]
    rw [List.getElem?_zipWith, hlo, hhi]
  have he := (mwedgeOK_sound h).2.2.2.2.2.1
  rw [he, hp] at hr
  simp only [rp, List.append_nil] at hr
  rw [List.getElem?_append_right (by omega), hU, Nat.add_sub_cancel_left] at hr
  exact congrArg (fun z => z.getD 0) hr

theorem checked_tail_extended {E : MWEdge} (h : mwedgeOK 10 E = true)
    (hp : E.pJL = 1) (hU : E.U2.length = E.U.length)
    (i : Nat) (hi : i ≤ E.J.length)
    (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i) :
    (E.J2 ++ rp E.V2 E.pJR).getD i 0 =
      (extendedCoeff E i + extendedLowCarry E i) % 10 +
      (extendedCoeff E (i - mwGam 10 E.B E.U E.J E.V E.C) +
        extendedHighCarry E (i - mwGam 10 E.B E.U E.J E.V E.C + 1)) % 10 := by
  by_cases hil : i < E.J.length
  · have hri : i - mwGam 10 E.B E.U E.J E.V E.C < E.J.length := by omega
    rw [extendedCoeff_eq E i hil, extendedLowCarry_eq E i hi,
      extendedCoeff_eq E _ hri, extendedHighCarry_eq h _ (by omega)]
    exact checked_nextJ_tail_digit h hp hU i hil hgi
  · have he : i = E.J.length := by omega
    subst i
    have hbit := (mwedgeOK_sound h).1.gam_le
    rcases (by omega : mwGam 10 E.B E.U E.J E.V E.C = 0 ∨
      mwGam 10 E.B E.U E.J E.V E.C = 1) with hg | hg
    · rw [hg, Nat.sub_zero]
      rw [show E.J.length = E.J.length + 0 by omega, extendedCoeff_after E 0]
      simp only [Nat.add_zero]
      rw [extendedLowCarry_eq E E.J.length (by omega), extendedHighCarry_after E 1]
      exact checked_boundary_zero h hp hU hg
    · rw [hg]
      have hj : 0 < E.J.length := by omega
      have hj' : E.J.length - 1 < E.J.length := by omega
      rw [extendedCoeff_eq E _ hj', extendedHighCarry_eq h _ (by omega)]
      have hc : extendedCoeff E E.J.length = E.V.getD 0 0 :=
        extendedCoeff_after E 0
      rw [hc, extendedLowCarry_eq E E.J.length (by omega)]
      exact checked_boundary_tail_digit h hp hU hg hj

end N76PhysicalBridge
