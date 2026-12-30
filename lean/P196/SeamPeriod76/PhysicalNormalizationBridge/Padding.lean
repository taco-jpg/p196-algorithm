import P196.SeamPeriod76.PhysicalNormalizationBridge.SourceLaws

namespace N76PhysicalBridge

open Agent120.Neutral MovingWall N76AssemblyMod11 LatticeBand

theorem coefficientAt_right (Q : Nat → List Nat) (t : Nat) (ht : t < 76)
    (hQ : (Q t).length = 18) (c : Nat) (hc : 40 + displacement t ≤ c) :
    coefficientAt Q t c =
      (((pieces t).right ++ (pieces t).V).getD (c - (40 + displacement t)) 0 : Int) := by
  have hn : extendedCoeff (edge Q t) (c - 22) =
      ((pieces t).right ++ (pieces t).V).getD (c - (40 + displacement t)) 0 := by
    change (((pieces t).left ++ Q (t % 76) ++ (pieces t).right) ++ (pieces t).V).getD _ 0 = _
    rw [Nat.mod_eq_of_lt ht, List.append_assoc]
    have hl : ((pieces t).left ++ Q t).length = displacement t + 18 := by
      simp only [List.length_append, source_left_length t ht, hQ]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), hl]
    congr 2
    omega
  exact congrArg Int.ofNat hn

theorem coefficientAt_bounds (Q : Nat → List Nat) (t c : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    0 ≤ coefficientAt Q t c ∧ coefficientAt Q t c ≤ 18 := by
  have hb := extendedCoeff_le hE (c - 22)
  unfold coefficientAt
  omega

theorem lowAt_bounds (Q : Nat → List Nat) (t c : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    0 ≤ lowAt Q t c ∧ lowAt Q t c ≤ 1 := by
  have hb := extendedLowCarry_le hE (c - 22)
  unfold lowAt
  omega

theorem highAt_bounds (Q : Nat → List Nat) (t c : Nat)
    (hE : mwedgeOK 10 (edge Q t) = true) :
    0 ≤ highAt Q t c ∧ highAt Q t c ≤ 1 := by
  have hb := extendedHighCarry_le hE (c - 22)
  unfold highAt
  omega

end N76PhysicalBridge
