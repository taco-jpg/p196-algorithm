import P196.OriginalMotifSaturatedCalendarObstruction

open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifSaturatedCalendarObstruction
set_option autoImplicit false
set_option Elab.async false

example : ∀ (S : Nat) (x y d g : Nat → Nat) (hS : 0 < S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (halt : ∀ t, g t + g (t+1) = 1),
    False :=
  @P196.OriginalMotifSaturatedCalendarObstruction.scalar_legal_neighbor_alternation_impossible

#print axioms P196.OriginalMotifSaturatedCalendarObstruction.scalar_legal_neighbor_alternation_impossible

example : ∀ (S p : Nat) (x y d g : Nat → Nat)
    (hS : 0 < S) (hp : 0 < p)
    (h : ∀ j, j < p →
      LegalScalarBoundary S (x j) (y j) (d j)
        (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x p = x 0) (hy : y p = y 0) (hd : d p = d 0),
    p ≠ 2 * (grownMiddle g 3 p - 3) :=
  @P196.OriginalMotifSaturatedCalendarObstruction.scalar_legal_finite_return_not_saturated

#print axioms P196.OriginalMotifSaturatedCalendarObstruction.scalar_legal_finite_return_not_saturated
