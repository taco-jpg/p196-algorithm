import P196.OriginalMotifScalarSpacedThreeReturn
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedThreeReturn
set_option autoImplicit false
example (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, g t=(if t%3=2 then 1 else 0))
    (hx : x (3*n)=x 0) (hy : y (3*n)=y 0)
    (hd : d (3*n)=d 0) : False :=
  spaced_three_legal_return_impossible S n hS hn x y d g h hcal hx hy hd
example (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<3*n → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, t<3*n → g t=(if t%3=2 then 1 else 0))
    (hx : x (3*n)=x 0) (hy : y (3*n)=y 0)
    (hd : d (3*n)=d 0) : False :=
  spaced_three_finite_return_impossible S n hS hn x y d g h hcal hx hy hd
#print axioms P196.OriginalMotifScalarSpacedThreeReturn.spaced_three_legal_return_impossible
#print axioms P196.OriginalMotifScalarSpacedThreeReturn.spaced_three_finite_return_impossible
