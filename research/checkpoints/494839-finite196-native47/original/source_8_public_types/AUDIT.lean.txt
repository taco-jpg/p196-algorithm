import P196.OriginalMotifScalarFiniteReturn
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFiniteReturn
set_option autoImplicit false
set_option Elab.async false

#check (scalar_legal_finite_return_periodic :
  ∀ (S p : Nat) (x y d g : Nat → Nat), 0 < p →
    (∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j)) →
    x p = x 0 → y p = y 0 → d p = d 0 →
    ∀ t, LegalScalarBoundary S (x (t%p)) (y (t%p)) (d (t%p))
      (x ((t+1)%p)) (y ((t+1)%p)) (d ((t+1)%p)) (g (t%p)))

#check (grownMiddle_periodic_prefix :
  ∀ (g : Nat → Nat) (L p t : Nat), t ≤ p →
    grownMiddle (fun j => g (j%p)) L t = grownMiddle g L t)

#check (scalar_legal_finite_return_orbit :
  ∀ (S L p t : Nat) (x y d g : Nat → Nat), 0 < S → 0 < p →
    (∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j)) →
    x p = x 0 → y p = y 0 → d p = d 0 →
    Lychrel196.orbit (scalarPacked S L (x 0) (y 0) (d 0)) t =
      scalarPacked S (grownMiddle (fun j => g (j%p)) L t)
        (x (t%p)) (y (t%p)) (d (t%p)))

#print axioms P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
#print axioms P196.OriginalMotifScalarFiniteReturn.grownMiddle_periodic_prefix
#print axioms P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_orbit
