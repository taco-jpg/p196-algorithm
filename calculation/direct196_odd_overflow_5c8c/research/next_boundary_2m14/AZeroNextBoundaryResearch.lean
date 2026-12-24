import P196.Direct196Overflow.FirstHitUniformFrontier

/-!
Research checkpoint for the next boundary after uniform14.
The two fixed controls below only preserve original saved scalar values.
The complete6859-cap calculation is computational evidence; the all-width
original-orbit exclusion is stated as an OPEN proposition, not a theorem.
-/
namespace Direct196Overflow.AZeroNextBoundaryResearch
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

/-- Pending universal obligation; no proof or acceptance is claimed. -/
def NextBoundaryExclusion : Prop :=
  ∀ (t m b : Nat) (d : Nat → Nat),
    105 ≤ t → 4 ≤ m → (b = 0 ∨ b = 11) →
    Canonical (orbit 196 t) d (2 * m + 14) →
    wordPrefix (columnSum d (2 * m + 14)) (m + 5) = ZeroGapA.target m b →
    DecimalDigits.carry (columnSum d (2 * m + 14)) (2 * m + 14) = 1 →
    (∀ u, u ≤ t → ¬ Palindrome (orbit 196 u)) →
    Palindrome (orbit 196 (t + 1)) → False

/-- Exact arithmetic for the two saved G values. This asserts neither
completeness of the finite cap classification nor membership in orbit196. -/
theorem fixed_next_boundary_controls :
    (step 170000006000170000006 = 770000077000770000077 ∧ Palindrome 770000077000770000077) ∧
    (step 170000007000070000006 = 770000077000770000077 ∧ Palindrome 770000077000770000077) := by
  decide +kernel

#print axioms fixed_next_boundary_controls
end Direct196Overflow.AZeroNextBoundaryResearch
