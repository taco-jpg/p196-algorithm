import P196.OriginalMotifScalarFourClock
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarFourClock
example (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0)
    (hg0 : g 0=0) (hg1 : g 1=0) (hg2 : g 2=0) (hg3 : g 3=1) :
    False := scalar_four_growth_last_impossible S x y d g hS h hx hy hd
      hg0 hg1 hg2 hg3
example (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 4=x 0) (hy : y 4=y 0) (hd : d 4=d 0) :
    False := scalar_legal_four_return_impossible S x y d g hS h hx hy hd
#print axioms P196.OriginalMotifScalarFourClock.scalar_four_growth_last_impossible
#print axioms P196.OriginalMotifScalarFourClock.scalar_legal_four_return_impossible
