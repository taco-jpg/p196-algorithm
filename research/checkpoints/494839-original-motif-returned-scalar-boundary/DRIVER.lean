import P196.OriginalMotifReturnedScalarBoundary
open DecimalDigits DecimalQuantitativeMass
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate
open P196.OriginalArithmeticGuard (V)
open P196.OriginalMotifScalarCoreProjection
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    let S := (f 0).left.length+1
    let n := fun j => V ((scalarCore (f j)).word 1)
    let x := fun j => n j % 10^S
    let y := fun j => n j / 10^(decimalLength (n j)-S)
    let d := fun j =>
      (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
    0 < S ∧
      x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
      ∃ grow : Nat → Nat,
        (∀ j (hj : j < p),
          grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow) ∧
        ∀ j, j < p →
          LegalScalarBoundary S (x j) (y j) (d j)
            (x (j+1)) (y (j+1)) (d (j+1)) (grow j) :=
  P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth

#print axioms P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar_with_growth

example :
  ∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hreturn : f p = f 0)
    (hinitial : (f 0).motif = [6] ∨ (f 0).motif = [12]),
    let S := (f 0).left.length+1
    let n := fun j => V ((scalarCore (f j)).word 1)
    let x := fun j => n j % 10^S
    let y := fun j => n j / 10^(decimalLength (n j)-S)
    let d := fun j =>
      (f j).motif.getD 0 0-9*((f j).motif.getD 0 0/10)
    0 < S ∧
      x p = x 0 ∧ y p = y 0 ∧ d p = d 0 ∧
      ∃ grow : Nat → Nat,
        ∀ j, j < p →
          LegalScalarBoundary S (x j) (y j) (d j)
            (x (j+1)) (y (j+1)) (d (j+1)) (grow j) :=
  P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar

#print axioms P196.OriginalMotifReturnedScalarBoundary.returned_scalar_core_legal_calendar
