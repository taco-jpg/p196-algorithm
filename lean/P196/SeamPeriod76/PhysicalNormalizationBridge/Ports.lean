import P196.SeamPeriod76.PhysicalNormalizationBridge.Boundary

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

theorem source_length (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hQ : (Q t).length = 18) :
    (edge Q t).J.length = displacement t + 18 + (pieces t).right.length := by
  change ((pieces t).left ++ Q (t % 76) ++ (pieces t).right).length = _
  rw [Nat.mod_eq_of_lt ht]
  simp only [List.length_append, source_left_length t ht, hQ]

theorem source_right_drop (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hQ : (Q t).length = 18) :
    (edge Q t).J.drop (displacement t + 18) = (pieces t).right := by
  change ((pieces t).left ++ Q (t % 76) ++ (pieces t).right).drop _ = _
  rw [Nat.mod_eq_of_lt ht]
  have hl : ((pieces t).left ++ Q t).length = displacement t + 18 := by
    simp only [List.length_append, source_left_length t ht, hQ]
  rw [← hl, List.drop_left]

theorem right_cut_carry (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hQ : (Q t).length = 18) (hE : mwedgeOK 10 (edge Q t) = true) :
    highCarry (edge Q t) (displacement t + 18) =
      (norm 10 (pieces t).right.reverse (rightInlet t)).2 := by
  unfold highCarry
  rw [source_right_drop Q t ht hQ, actual_right_inlet Q t hE]

theorem padding_coeff (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hQ : (Q t).length = 18) (j : Nat) :
    coeff (edge Q t) (displacement t + 18 + j) = (pieces t).right.getD j 0 := by
  change ((pieces t).left ++ Q (t % 76) ++ (pieces t).right).getD _ 0 = _
  rw [Nat.mod_eq_of_lt ht]
  have hl : ((pieces t).left ++ Q t).length = displacement t + 18 := by
    simp only [List.length_append, source_left_length t ht, hQ]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem lowCarry_zero_of_small {E : MWEdge} (hE : mwedgeOK 10 E = true)
    (i : Nat) (hi : i < E.J.length) (hv : coeff E i ≤ 8) : lowCarry E (i + 1) = 0 := by
  have hc := lowCarry_le hE i
  rw [lowCarry_step E i hi]
  omega

theorem highCarry_zero_of_small {E : MWEdge} (hE : mwedgeOK 10 E = true)
    (i : Nat) (hi : i < E.J.length) (hv : coeff E i ≤ 8) : highCarry E i = 0 := by
  have hc := highCarry_le hE (i + 1)
  rw [highCarry_step E i hi]
  omega

theorem lowCarry_one_of_large {E : MWEdge} (hE : mwedgeOK 10 E = true)
    (i : Nat) (hi : i < E.J.length) (hv : 10 ≤ coeff E i) : lowCarry E (i + 1) = 1 := by
  have hc := lowCarry_le hE i
  have hb := coeff_le hE i
  rw [lowCarry_step E i hi]
  omega

theorem extendedLowCarry_le {E : MWEdge} (hE : mwedgeOK 10 E = true) (i : Nat) :
    extendedLowCarry E i ≤ 1 := by
  have hh := (mwedgeOK_sound hE).1
  apply norm_carry_le_one 10 (by omega) _ _ _ hh.cU_le
  intro v hv
  have hv' := List.mem_of_mem_take hv
  rcases List.mem_append.mp hv' with hJ | hV
  · exact hh.boundJ v hJ
  · exact hh.boundV v hV

end N76PhysicalBridge
