import Std

/-! Source-only scalar partial for the fourth coefficient of the
actual predecessor of a growing 2,7,7,7 ancestor. No physical existence
or actual-orbit exclusion is asserted. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The fourth-cell alternative with emission 5+9*c.
All four parameters are bounded carry bits; the high quotient is literal. -/
theorem nongrowth_fourth_five_affine
    (x a b c h : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1)
    (_hc : c ≤ 1) (_hh : h ≤ 1)
    (_ht : 1 - b = (x + h) / 10)
    (_he : 5 + 9 * c = (x + (1 - a)) % 10 + (x + h) % 10) :
    (x + (1 - a)) / 10 = 1 - b ∧
    ((c = 0 ∧ x = 2 + 10 * (1 - b) ∧ h = a) ∨
     (c = 1 ∧ x = 6 + a + 10 * (1 - b) ∧ h = 1 - a)) := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  have hhCases : h = 0 ∨ h = 1 := by omega
  rcases haCases with rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    rcases hhCases with rfl | rfl <;> omega

#print axioms nongrowth_fourth_five_affine

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth
