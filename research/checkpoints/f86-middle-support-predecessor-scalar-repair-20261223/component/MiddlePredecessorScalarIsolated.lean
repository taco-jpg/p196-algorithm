import Lean.Elab.Tactic.Omega

namespace P196.Research.MiddlePredecessorScalarIsolated
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem middle_predecessor_scalar
    (a z delta back low y : Nat)
    (hDelta : delta ≤ 1) (hLow : low ≤ 1)
    (hBackEq : back = (a + delta) / 10)
    (hBalance : a + back + 2 = 1 + 10 * low)
    (hy : y = (z + low) % 10 + (a + delta) % 10) :
    a = 9 ∧ low = 1 ∧ delta = 0 ∧ 9 ≤ y := by
  have hCore : a = 9 ∧ back = 0 ∧ low = 1 ∧ delta = 0 := by
    clear hy
    have hl : low = 1 := by
      clear hBackEq hDelta
      omega
    have hSum : a + back = 9 := by omega
    have hb : back = 0 := by
      by_cases hb : back = 0
      · exact hb
      · have ha8 : a ≤ 8 := by omega
        have hlt : a + delta < 10 := by omega
        have hDiv : (a + delta) / 10 = 0 := Nat.div_eq_of_lt hlt
        omega
    have ha : a = 9 := by omega
    have hd : delta = 0 := by
      by_cases hd : delta = 0
      · exact hd
      · have hd1 : delta = 1 := by omega
        rw [ha, hd1] at hBackEq
        omega
    exact ⟨ha, hb, hl, hd⟩
  obtain ⟨ha, _hb, hl, hd⟩ := hCore
  refine ⟨ha, hl, hd, ?_⟩
  rw [ha, hl, hd] at hy
  omega



theorem checked_middle_predecessor_scalar
    (a z delta back low y : Nat)
    (hDelta : delta ≤ 1) (hLow : low ≤ 1)
    (hBackEq : back = (a + delta) / 10)
    (hBalance : a + back + 2 = 1 + 10 * low)
    (hy : y = (z + low) % 10 + (a + delta) % 10) :
    a = 9 ∧ low = 1 ∧ delta = 0 ∧ 9 ≤ y :=
  middle_predecessor_scalar a z delta back low y hDelta hLow hBackEq hBalance hy

#print axioms checked_middle_predecessor_scalar
end P196.Research.MiddlePredecessorScalarIsolated
