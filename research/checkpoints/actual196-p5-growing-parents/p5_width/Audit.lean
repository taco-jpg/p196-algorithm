import P5GrowingWidthBounds
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization DecimalZeroGap
open P196.Direct196Nongrowth.PFiveFourFifteenNineGrowing
set_option autoImplicit false
set_option pp.funBinderTypes true
set_option pp.explicit true

#check @profile_width_bounds
#check @canonical_supplied_growing_width_bounds
#print axioms profile_width_bounds
#print axioms canonical_supplied_growing_width_bounds

example (q : Nat → Nat) (N z : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hProfile : GrowingProfile q N z) :
    9 ≤ N ∧ (q 4=9 → 10 ≤ N) ∧ (z=14 → 11 ≤ N) :=
  profile_width_bounds q N z hq hN hProfile

example (n t : Nat) (ht : 1 ≤ t) (q p : Nat → Nat) (N L z : Nat)
    (hq : Canonical (orbit n (t-1)) q N) (hp : Canonical (orbit n t) p L)
    (hL : 5 ≤ L) (hz : z=13 ∨ z=14)
    (hGrow : carry (columnSum q N) N=1)
    (hWord : columnSum p L 0=5 ∧ columnSum p L 1=4 ∧
      columnSum p L 2=15 ∧ columnSum p L 3=9 ∧ columnSum p L 4=z) :
    10 ≤ L ∧ 9 ≤ N ∧ (z=14 → 12 ≤ L ∧ 11 ≤ N) ∧
    (columnSum q N 4=9 → 11 ≤ L ∧ 10 ≤ N) ∧
    N+1=L ∧ nextWidth (columnSum q N) N=L ∧
    (∀ i, i<L → nextColumns (columnSum q N) N i=columnSum p L i) ∧
    GrowingProfile (columnSum q N) N z :=
  canonical_supplied_growing_width_bounds n t ht q p N L z hq hp hL hz hGrow hWord
