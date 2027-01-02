import P196.OriginalMotifScalarTwelveReturnObstruction
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTwelveReturnObstruction
set_option autoImplicit false
set_option Elab.async false

#check (scalar_legal_finite_even_growth_ne_twelve :
  ∀ (S p A : Nat) (x y d g : Nat → Nat), 0 < S → 0 < p →
    (∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j)) →
    x p = x 0 → y p = y 0 → d p = d 0 →
    budgetSum g p = 2*A → p ≠ 12)

#check (returned_scalar_core_period_ne_twelve :
  ∀ (p : Nat), 0 < p → ∀ (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1))),
    f p = f 0 → ((f 0).motif = [6] ∨ (f 0).motif = [12]) →
    p ≠ 12)

#print axioms P196.OriginalMotifScalarTwelveReturnObstruction.scalar_legal_finite_even_growth_ne_twelve
#print axioms P196.OriginalMotifScalarTwelveReturnObstruction.returned_scalar_core_period_ne_twelve
