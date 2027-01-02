import P196.OriginalMotifScalarLowerTight
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarLowerTight
set_option autoImplicit false
example : ∀ (S p : Nat) (x y d g : Nat → Nat), 0<S → 0<p →
    (∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x (i+1)) (y (i+1)) (d (i+1)) (g i)) →
    x p=x 0 → y p=y 0 → d p=d 0 →
    p=4*(grownMiddle g 3 p-3) →
    ∃ o, o<4 ∧ p%4=0 ∧ ∀ i, i<p →
      g i=(if (o+i)%4=3 then 1 else 0) :=
  scalar_legal_lower_tight_calendar
example : ∀ (S p : Nat) (x y d g : Nat → Nat), 0<S → 0<p →
    (∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
      (x (i+1)) (y (i+1)) (d (i+1)) (g i)) →
    x p=x 0 → y p=y 0 → d p=d 0 →
    p=4*(grownMiddle g 3 p-3) → False :=
  scalar_legal_lower_tight_return_impossible
#print axioms P196.OriginalMotifScalarLowerTight.scalar_legal_lower_tight_calendar
#print axioms P196.OriginalMotifScalarLowerTight.scalar_legal_lower_tight_return_impossible
