import MiddlePredecessorScalarIsolated

namespace P196.Research.MiddlePredecessorScalarIsolatedAudit
open P196.Research.MiddlePredecessorScalarIsolated
set_option autoImplicit false
set_option Elab.async false

theorem literal
    (a z delta back low y : Nat)
    (hDelta : delta ≤ 1) (hLow : low ≤ 1)
    (hBackEq : back = (a + delta) / 10)
    (hBalance : a + back + 2 = 1 + 10 * low)
    (hy : y = (z + low) % 10 + (a + delta) % 10) :
    a = 9 ∧ low = 1 ∧ delta = 0 ∧ 9 ≤ y :=
  checked_middle_predecessor_scalar a z delta back low y hDelta hLow hBackEq hBalance hy
#print axioms literal
end P196.Research.MiddlePredecessorScalarIsolatedAudit
