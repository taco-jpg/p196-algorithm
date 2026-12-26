import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! Actual carries inside the accepted N76 junction.  No independent integer
model, selected domain, projected row, or recurrence is assumed. -/
namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11

def coeff (E : MWEdge) (i : Nat) : Nat := E.J.getD i 0

def lowCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 (E.J.take i) (mwcU 10 E.B E.U)).2

def highCarry (E : MWEdge) (i : Nat) : Nat :=
  (norm 10 (E.J.drop i).reverse (mwcVb 10 E.B E.U E.J E.V E.C)).2

theorem coeff_le {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    coeff E i ≤ 18 := by
  have hJ := (mwedgeOK_sound h).1.boundJ
  unfold coeff
  by_cases hi : i < E.J.length
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using hJ _ (List.getElem_mem hi)
  · simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : E.J.length ≤ i), Option.getD_none]
    omega

theorem lowCarry_le {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    lowCarry E i ≤ 1 := by
  have hE := (mwedgeOK_sound h).1
  exact norm_carry_le_one 10 (by omega) _ _
    (fun v hv => hE.boundJ v (List.mem_of_mem_take hv)) hE.cU_le

theorem highCarry_le {E : MWEdge} (h : mwedgeOK 10 E = true) (i : Nat) :
    highCarry E i ≤ 1 := by
  have hE := (mwedgeOK_sound h).1
  exact norm_carry_le_one 10 (by omega) _ _
    (fun v hv => hE.boundJ v (List.mem_of_mem_drop (List.mem_reverse.mp hv))) hE.cVb_le

theorem lowCarry_step (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    lowCarry E (i + 1) = (coeff E i + lowCarry E i) / 10 := by
  simp only [lowCarry, coeff, List.take_succ_eq_append_getElem hi,
    norm_append, norm_cons, norm_nil, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem highCarry_step (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    highCarry E i = (coeff E i + highCarry E (i + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hi, List.reverse_cons, norm_append]
  simp only [norm_cons, norm_nil]
  simp only [coeff, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

theorem low_digit_interval (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    0 ≤ (coeff E i : Int) + lowCarry E i - 10 * lowCarry E (i + 1) ∧
    (coeff E i : Int) + lowCarry E i - 10 * lowCarry E (i + 1) ≤ 9 := by
  have hs := lowCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i + lowCarry E i) 10
  have hb := Nat.mod_lt (coeff E i + lowCarry E i) (by omega : 0 < 10)
  omega

theorem high_digit_interval (E : MWEdge) (i : Nat) (hi : i < E.J.length) :
    0 ≤ (coeff E i : Int) + highCarry E (i + 1) - 10 * highCarry E i ∧
    (coeff E i : Int) + highCarry E (i + 1) - 10 * highCarry E i ≤ 9 := by
  have hs := highCarry_step E i hi
  have hd := Nat.mod_add_div (coeff E i + highCarry E (i + 1)) 10
  have hb := Nat.mod_lt (coeff E i + highCarry E (i + 1)) (by omega : 0 < 10)
  omega

end N76PhysicalBridge
