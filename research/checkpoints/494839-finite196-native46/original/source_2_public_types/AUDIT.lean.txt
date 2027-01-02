import P196.OriginalMotifScalarBoundaryForward
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
set_option Elab.async false

example :
  ∀ (S L x y d x' y' d' g : Nat)
      (hS : 0 < S) (hL : 0 < L)
      (hx : x < 10^S) (hyl : 10^(S-1) ≤ y) (hyu : y < 10^S)
      (hx' : x' < 10^S) (hyl' : 10^(S-1) ≤ y') (hyu' : y' < 10^S)
      (hd : d = 3 ∨ d = 6) (hd' : d' = 9-d) (hg : g ≤ 1)
      (hstep : Lychrel196.step (scalarPacked S L x y d) =
        scalarPacked S (L+g) x' y' d'),
      LegalScalarBoundary S x y d x' y' d' g :=
  P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_legal

example :
  ∀ (S L x y d x' y' d' g : Nat)
      (hS : 0 < S) (hL : 0 < L)
      (hx : x < 10^S) (hyl : 10^(S-1) ≤ y) (hyu : y < 10^S)
      (hx' : x' < 10^S) (hyl' : 10^(S-1) ≤ y') (hyu' : y' < 10^S)
      (hd : d = 3 ∨ d = 6) (hd' : d' = 9-d) (hg : g ≤ 1),
      (Lychrel196.step (scalarPacked S L x y d) =
        scalarPacked S (L+g) x' y' d') ↔
      LegalScalarBoundary S x y d x' y' d' g :=
  P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_iff_legal

#print axioms P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_legal
#print axioms P196.OriginalMotifScalarBoundaryForward.scalar_packed_step_iff_legal
