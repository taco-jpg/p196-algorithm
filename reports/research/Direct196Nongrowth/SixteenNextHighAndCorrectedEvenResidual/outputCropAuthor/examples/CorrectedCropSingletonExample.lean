import P196.Direct196Nongrowth.CorrectedCropOutputTransport

/-! Finite local witness only. This is not an orbit196 or crop-ancestor witness. -/
namespace P196.Direct196Nongrowth.CorrectedCropSingletonExample
open DecimalDigits FoldedDecimal DecimalZeroGap
open P196.Direct196Nongrowth.CorrectedCropOutputTransport
set_option autoImplicit false

private def u (i : Nat) : Nat :=
  if i = 0 then 10 else if i = 1 then 8 else if i = 2 then 10 else 0

private def v (i : Nat) : Nat := if i = 0 then 9 else 0

private theorem u_admissible : Admissible 3 u := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  · intro i hi hMiddle
    have h : i = 1 := by omega
    subst i
    decide

example :
    Admissible 3 u ∧ BoundaryCorrected u v 1 1 ∧
    1 + 2 * 1 = 3 ∧ carry u 1 = 1 ∧ backCarry u 3 1 = 0 ∧
    u 1 = 8 ∧ backCarry u 3 2 = 1 ∧ carry v 1 = 0 ∧
    ¬ (carry v 1 = 1 ↔ u 1 = 8 ∧ backCarry u 3 2 = 1) := by
  refine ⟨u_admissible, ?_, by decide⟩
  refine ⟨by decide, by decide, ?_⟩
  intro i hi0 hi
  omega

end P196.Direct196Nongrowth.CorrectedCropSingletonExample
