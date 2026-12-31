import Lean

/-!
Two finite affine-decimal implications used by the actual N76 moving-seam
bridge. The exceptional 6/15 and 12/17 branches are the same local mechanism
already present in `P196.Obstructions.AlternatingScalarBoundary` (notably its
`twelveBad_fiber` and `viable_predecessor_twelve`). This module supplies the
precise arithmetic form needed after extracting actual edge equations; it
does not restate the prior infinite-trace rigidity or assert a seam exclusion.
-/
namespace N76Construction.R6ClockAlgebra

set_option Elab.async false

/-- A normalized predecessor of the fixed even 6 / odd 12 clock has two
coefficient options, and its actual low digit is at most seven. -/
theorem decimal_predecessor (x a b h : Int)
    (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1)
    (hh : 0 ≤ h ∧ h ≤ 1)
    (hlow : 0 ≤ x + a - 10 * b ∧ x + a - 10 * b ≤ 9) :
    (hhigh : 0 ≤ x - 10 * h ∧ x - 10 * h ≤ 9) →
    (hemitted : x - 10 * h + b = 6) →
    ((x = 6 ∨ x = 15) ∧ x + a - 10 * b ≤ 7) := fun _hhigh hemitted => by
  rcases (by omega : b = 0 ∨ b = 1) with hb0 | hb1 <;>
    rcases (by omega : h = 0 ∨ h = 1) with hh0 | hh1 <;> omega

/-- The odd fold eliminates the exceptional 17 / 15 branch once the
preceding actual emission bounds the odd coefficient by sixteen. -/
theorem odd_fold (y z a b : Int)
    (ha : 0 ≤ a ∧ a ≤ 1) :
    (hb : 0 ≤ b ∧ b ≤ 1) →
    (hlow : 0 ≤ y + a - 10 ∧ y + a - 10 ≤ 9) →
    (hhigh : 0 ≤ y + 1 - 10 * b ∧ y + 1 - 10 * b ≤ 9) →
    (hemitted : z = (y + a - 10) + (y + 1 - 10 * b)) →
    (hz : z = 6 ∨ z = 15) →
    (hy : y ≤ 16) →
    (y = 12 ∧ z = 6) := fun _hb hlow hhigh hemitted hz hy => by
  omega

#print axioms decimal_predecessor
#print axioms odd_fold

end N76Construction.R6ClockAlgebra
