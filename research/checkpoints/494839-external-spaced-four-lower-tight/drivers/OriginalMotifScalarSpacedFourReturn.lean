import P196.OriginalMotifScalarSpacedFourReturn
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedFourReturn
set_option autoImplicit false
example (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, g t=(if t%4=3 then 1 else 0))
    (hx : x (4*n)=x 0) (hy : y (4*n)=y 0)
    (hd : d (4*n)=d 0) : False :=
  spaced_four_legal_return_impossible S n hS hn x y d g h hcal hx hy hd
example (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<4*n → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, t<4*n → g t=(if t%4=3 then 1 else 0))
    (hx : x (4*n)=x 0) (hy : y (4*n)=y 0)
    (hd : d (4*n)=d 0) : False :=
  spaced_four_finite_return_impossible S n hS hn x y d g h hcal hx hy hd
#print axioms spaced_four_legal_return_impossible
#print axioms spaced_four_finite_return_impossible
