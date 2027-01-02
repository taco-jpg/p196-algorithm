import P196.OriginalMotifScalarTenClock
open P196.OriginalMotifScalarTenClock
open P196.OriginalMotifScalarBoundaryLift

set_option autoImplicit false
example
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) : False :=
  scalar_legal_ten_return_impossible S x y d g hS h hx hy hd
#print axioms scalar_legal_ten_return_impossible
example
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ j, j<10 → LegalScalarBoundary S (x j) (y j) (d j)
      (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) : False :=
  scalar_legal_finite_ten_return_impossible S x y d g hS h hx hy hd
#print axioms scalar_legal_finite_ten_return_impossible
