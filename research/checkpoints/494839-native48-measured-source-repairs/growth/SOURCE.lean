import P196.OriginalMotifReturnedScalarBoundary
import P196.OriginalMotifCalendarGrowthBudget

/-!
A complete original singleton-six/twelve Frame return supplies its
canonical closed scalar boundary calendar with the exact original copy
budget. The same existential growth schedule supplied by the returned
boundary theorem is retained, including its cyclic NEXT-overflow identity.

The copy counter below is defined directly from the original edges'
added fields, with zero outside the finite period. No individual gain
of a projected core edge is substituted for an original edge's gain.
Both imported mathematical results remain source-only pending native.
No cap-cycle exclusion, all-S search, or safety transfer is asserted.
-/
namespace P196.OriginalMotifReturnedScalarGrowthCalendar

open DecimalQuantitativeMass
open P196.OriginalArithmeticGuard (V)
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifReturnedScalarBoundary
open P196.OriginalMotifCalendarGrowthBudget

set_option autoImplicit false
set_option Elab.async false

/-- One canonical legal calendar, with its actual next-overflow schedule
and total numeric growth exactly twice the original total copy gain. -/
theorem returned_scalar_core_legal_calendar_budget
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]) :
    let S := (f 0).left.length+1
    let n := fun j => V ((scalarCore (f j)).word 1)
    let x := fun j => n j % 10^S
    let y := fun j => n j / 10^(decimalLength (n j)-S)
    let d := fun j =>
      (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
    let originalGain : Nat → Nat := fun j =>
      if hj : j < p then (e j hj).added else 0
    0 < S ∧
      x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
      ∃ grow : Nat → Nat,
        (∀ j (hj : j < p),
          grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow) ∧
        (∀ j, j < p →
          LegalScalarBoundary S (x j) (y j) (d j)
            (x (j+1)) (y (j+1)) (d (j+1)) (grow j)) ∧
        budgetSum grow p = 2 * budgetSum originalGain p := by
  let gain : Nat → Nat := fun j =>
    if hj : j < p then (e j hj).added else 0
  have hgain : ∀ j (hj : j < p), gain j = (e j hj).added := by
    intro j hj
    simp only [gain, dif_pos hj]
  have hsingleton : (f 0).motif.length = 1 := by
    rcases hinitial with h6 | h12
    · rw [h6] <;> rfl
    · rw [h12] <;> rfl
  have h := returned_scalar_core_legal_calendar_with_growth
    p hp f e hreturn hinitial
  dsimp only at h ⊢
  obtain ⟨hS, hx, hy, hd, grow, hGrow, hLegal⟩ := h
  have hb := returned_calendar_growth_budget
    p hp f e hreturn grow gain hGrow hgain
  have htotal : budgetSum grow p = 2 * budgetSum gain p := by
    simpa only [hsingleton, Nat.one_mul] using hb
  exact ⟨hS, hx, hy, hd, grow, hGrow, hLegal, htotal⟩

#print axioms P196.OriginalMotifReturnedScalarGrowthCalendar.returned_scalar_core_legal_calendar_budget

end P196.OriginalMotifReturnedScalarGrowthCalendar
