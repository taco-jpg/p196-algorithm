import Std

/-! SOURCE_ONLY_UNCOMPILED.
The matched ordinary010/reflected110 state at the seventh column.
The upper bound is supplied by the SAME growing Q predecessor. -/
namespace P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

theorem six_ten_seventh_forced_nines
    (a b c g x y z : Nat)
    (ha : a ≤ 11) (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (hA : 1 = (a + x) / 10)
    (hB : 1 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * (a / 10 + 1) = 2 * a + x)
    (hBC : c + 10 * ((b + 1) / 10 + 1) = 2 * b + 1 + y)
    (hCG : g + 10 * (c / 10) = 2 * c + z) :
    a = 9 ∧ b = 9 ∧ c = 0 ∧ x = 1 ∧ y = 1 ∧
    (g = 0 ∨ g = 1) ∧ z = g := by
  have ha9 : a = 9 := by omega
  have hx1 : x = 1 := by omega
  have hb9 : b = 9 := by omega
  have hy1 : y = 1 := by omega
  have hc0 : c = 0 := by omega
  have hgz : g = z := by omega
  exact ⟨ha9, hb9, hc0, hx1, hy1, by omega, hgz.symm⟩

#print axioms six_ten_seventh_forced_nines
end P196.Direct196Nongrowth.Earlier000TenOneSixTenSeventhScalar
