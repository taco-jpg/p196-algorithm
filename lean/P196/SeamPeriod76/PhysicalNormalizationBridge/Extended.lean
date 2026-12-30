import P196.SeamPeriod76.PhysicalNormalizationBridge.Ports

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

def extendedCoeff (E : MWEdge) (i : Nat) : Nat := (E.J ++ E.V).getD i 0

def extendedHighCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 ((E.J ++ E.V).drop i).reverse (mwcVb 10 E.B E.U E.J E.V E.C)).2

theorem inner_high_fixed {E : MWEdge} (hE : mwedgeOK 10 E = true) :
    (norm 10 E.V.reverse (mwcVb 10 E.B E.U E.J E.V E.C)).2 =
      mwcVb 10 E.B E.U E.J E.V E.C := by
  have hh := (mwedgeOK_sound hE).1
  exact norm_carry_idem 10 (by omega) E.V.reverse
    (fun v hv => hh.boundV v (List.mem_reverse.mp hv)) _ hh.eC_le

theorem extendedCoeff_eq (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    extendedCoeff E i = coeff E i := by
  simp only [extendedCoeff, coeff, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

theorem extendedHighCarry_eq {E : MWEdge} (hE : mwedgeOK 10 E = true)
    (i : Nat) (hi : i ≤ E.J.length) :
    extendedHighCarry E i = highCarry E i := by
  unfold extendedHighCarry highCarry
  rw [List.drop_append_of_le_length hi, List.reverse_append, norm_append,
    inner_high_fixed hE]

theorem extendedCoeff_after (E : MWEdge) (j : Nat) :
    extendedCoeff E (E.J.length + j) = E.V.getD j 0 := by
  simp only [extendedCoeff, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem extendedHighCarry_after (E : MWEdge) (j : Nat) :
    extendedHighCarry E (E.J.length + j) =
      (norm 10 (E.V.drop j).reverse (mwcVb 10 E.B E.U E.J E.V E.C)).2 := by
  unfold extendedHighCarry
  rw [List.drop_append]

theorem extendedLow_step (E : MWEdge) (i : Nat) (hi : i < (E.J ++ E.V).length) :
    extendedLowCarry E (i + 1) =
      (extendedCoeff E i + extendedLowCarry E i) / 10 := by
  simp only [extendedLowCarry, extendedCoeff, List.take_succ_eq_append_getElem hi,
    norm_append, norm_cons, norm_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem extendedHigh_step (E : MWEdge) (i : Nat) (hi : i < (E.J ++ E.V).length) :
    extendedHighCarry E i =
      (extendedCoeff E i + extendedHighCarry E (i + 1)) / 10 := by
  unfold extendedHighCarry
  rw [List.drop_eq_getElem_cons hi, List.reverse_cons, norm_append]
  simp only [norm_cons, norm_nil]
  simp only [extendedCoeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem extended_low_interval (E : MWEdge) (i : Nat) (hi : i < (E.J ++ E.V).length) :
    0 ≤ (extendedCoeff E i : Int) + extendedLowCarry E i - 10 * extendedLowCarry E (i + 1) ∧
    (extendedCoeff E i : Int) + extendedLowCarry E i - 10 * extendedLowCarry E (i + 1) ≤ 9 := by
  have hs := extendedLow_step E i hi
  have hd := Nat.mod_add_div (extendedCoeff E i + extendedLowCarry E i) 10
  have hb := Nat.mod_lt (extendedCoeff E i + extendedLowCarry E i) (by omega : 0 < 10)
  omega

theorem extended_high_interval (E : MWEdge) (i : Nat) (hi : i < (E.J ++ E.V).length) :
    0 ≤ (extendedCoeff E i : Int) + extendedHighCarry E (i + 1) - 10 * extendedHighCarry E i ∧
    (extendedCoeff E i : Int) + extendedHighCarry E (i + 1) - 10 * extendedHighCarry E i ≤ 9 := by
  have hs := extendedHigh_step E i hi
  have hd := Nat.mod_add_div (extendedCoeff E i + extendedHighCarry E (i + 1)) 10
  have hb := Nat.mod_lt (extendedCoeff E i + extendedHighCarry E (i + 1)) (by omega : 0 < 10)
  omega

theorem extendedHighCarry_le {E : MWEdge} (hE : mwedgeOK 10 E = true) (i : Nat) :
    extendedHighCarry E i ≤ 1 := by
  have hh := (mwedgeOK_sound hE).1
  apply norm_carry_le_one 10 (by omega) _ _ _ hh.cVb_le
  intro v hv
  have hv' := List.mem_of_mem_drop (List.mem_reverse.mp hv)
  rcases List.mem_append.mp hv' with hJ | hV
  · exact hh.boundJ v hJ
  · exact hh.boundV v hV

theorem extendedCoeff_le {E : MWEdge} (hE : mwedgeOK 10 E = true) (i : Nat) :
    extendedCoeff E i ≤ 18 := by
  have hh := (mwedgeOK_sound hE).1
  by_cases hi : i < (E.J ++ E.V).length
  · simp only [extendedCoeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
    have hv := List.getElem_mem hi
    rcases List.mem_append.mp hv with hJ | hV
    · exact hh.boundJ _ hJ
    · exact hh.boundV _ hV
  · simp only [extendedCoeff, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : (E.J ++ E.V).length ≤ i), Option.getD_none]
    omega

end N76PhysicalBridge
