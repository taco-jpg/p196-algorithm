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
    omega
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
