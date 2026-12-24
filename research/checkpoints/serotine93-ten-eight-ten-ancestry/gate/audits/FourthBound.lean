import P196.Actual196NongrowthAdjacency.TenEightTenFourthBound

open DecimalDigits FoldedDecimal Lychrel196 DecimalPrefixObstruction
open P196.Actual196NongrowthAdjacency.TenEightTenFourthBound

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.two_step_fourth_le_ten :
  ∀ (r : Nat → Nat) (L : Nat) (_ha : Admissible L r)
    (_hg : carry (nextColumns r L) (nextWidth r L) = 1)
    (_hp : Prefix
      (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth (nextColumns r L) (nextWidth r L)) 10 8 10),
    nextColumns (nextColumns r L) (nextWidth r L) 3 ≤ 10)

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.numeric_after_four_fourth_le_ten :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (_h : Canonical (orbit n t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    columnSum d L 3 ≤ 10)

#check (P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.actual196_after_four_fourth_le_ten :
  ∀ (t : Nat) (_ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (_h : Canonical (orbit 196 t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10),
    columnSum d L 3 ≤ 10)

#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.two_step_fourth_le_ten
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.numeric_after_four_fourth_le_ten
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFourthBound.actual196_after_four_fourth_le_ten
