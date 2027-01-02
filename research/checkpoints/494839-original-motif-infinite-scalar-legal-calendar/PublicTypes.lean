import P196.OriginalMotifInfiniteScalarLegalCalendar

open DecimalQuantitativeMass
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifCalendarGrowthBudget
open P196.OriginalMotifInfiniteScalarLegalCalendar

set_option autoImplicit false
set_option Elab.async false

example
    (f : Nat → Frame)
    (e : ∀ j : Nat, MotifEdge (f j) (f (j+1)))
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12])
    (U : Nat) :
    ∃ a p : Nat, U ≤ a ∧ 0 < p ∧
      scalarCore (f (a+p)) = scalarCore (f a) ∧
      let S := (f a).left.length+1
      let n := fun j => V ((scalarCore (f (a+j))).word 1)
      let x := fun j => n j % 10^S
      let y := fun j => n j / 10^(decimalLength (n j)-S)
      let d := fun j =>
        (f (a+j)).motif.getD 0 0-9*((f (a+j)).motif.getD 0 0/10)
      let terminalGain : Nat → Nat := fun j =>
        if j < p then
          (if (e (a+j)).overflow = 0 then 0
            else (f (a+j)).center.toList.length)
        else 0
      0 < S ∧
        x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
        ∃ grow : Nat → Nat,
          (∀ j, j < p →
            grow j = (e (a+((j+1) % p))).overflow) ∧
          (∀ j, j < p →
            LegalScalarBoundary S (x j) (y j) (d j)
              (x (j+1)) (y (j+1)) (d (j+1)) (grow j)) ∧
          budgetSum grow p = 2 * budgetSum terminalGain p :=
  infinite_scalar_legal_calendar f e hinitial U

#print axioms P196.OriginalMotifInfiniteScalarLegalCalendar.infinite_scalar_legal_calendar
