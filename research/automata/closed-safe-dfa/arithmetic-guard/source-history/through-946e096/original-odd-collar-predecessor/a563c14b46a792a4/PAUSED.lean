import P196.OriginalArithmeticGuard.NearFullEntry

/-!
Source-only intrinsic predecessor restriction. This draft is separate from
the native verification controls and has not been compiled.
-/
namespace P196.OriginalArithmeticGuard.OddCollarPredecessor

open DecimalDigits FoldedDecimal
open P196.OriginalArithmeticGuard.NearFullEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- The actual center carry and center coefficient of a flat odd predecessor
are constrained by the SAME next center. No orbit or finite-search premise
is used. -/
theorem flat_center_predecessor (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2 * m + 1) q)
    (hF : carry q (2 * m + 1) = 0)
    (hLow : 10 ≤ nextColumns q (2 * m + 1) m)
    (hHigh : nextColumns q (2 * m + 1) m ≤ 18) :
    (nextColumns q (2 * m + 1) m = 10 ∧
      carry q m = 1 ∧ (q m = 4 ∨ q m = 14)) ∨
    (nextColumns q (2 * m + 1) m = 12 ∧
      carry q m = 0 ∧ (q m = 6 ∨ q m = 16)) ∨
    (nextColumns q (2 * m + 1) m = 14 ∧
      carry q m = 1 ∧ (q m = 6 ∨ q m = 16)) ∨
    (nextColumns q (2 * m + 1) m = 16 ∧
      carry q m = 0 ∧ (q m = 8 ∨ q m = 18)) ∨
    (nextColumns q (2 * m + 1) m = 18 ∧
      carry q m = 1 ∧ (q m = 8 ∨ q m = 18)) := by
  have he := odd_center_no_overflow q m hF
  have hq := ha.2.2.1 m (by omega)
  have hp := ha.2.2.2.2 m (by omega) (by omega)
  have hb := carry_bounded q (2 * m + 1) ha.2.2.1 m (by omega)
  omega

#print axioms flat_center_predecessor

end P196.OriginalArithmeticGuard.OddCollarPredecessor
