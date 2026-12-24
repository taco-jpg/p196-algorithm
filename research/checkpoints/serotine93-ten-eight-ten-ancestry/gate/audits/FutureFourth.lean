import P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth

open DecimalDigits FoldedDecimal Lychrel196
open DecimalPrefixObstruction

set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth.canonical1000_fourth_class_of_two_nines :
  ∀ (n : Nat) (d : Nat → Nat) (L : Nat)
    (_hcan : Canonical n d L) (_hL : 3 ≤ L)
    (_hq2 : columnSum d L 2 = 10)
    (_hg : carry (columnSum d L) L = 1)
    (_h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (_h1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (_h2 : carry (nextColumns (nextColumns
      (nextColumns (columnSum d L) L) (L + 1)) (L + 1)) (L + 1) = 0)
    (_hpal : Palindrome (step (step (step (step n)))))
    (_hn1 : nextColumns (columnSum d L) L 1 = 9)
    (_hn2 : nextColumns (columnSum d L) L 2 = 9),
    8 ≤ L ∧ nextColumns (columnSum d L) L 3 = 9 ∧
      (columnSum d L 3 = 8 ∨ columnSum d L 3 = 17))

#check (P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth.actual196_fourth_eq_eight :
  ∀ (t : Nat) (_ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hcan : Canonical (orbit 196 t) d L)
    (_hp : Prefix (columnSum d L) L 10 8 10)
    (_hg : carry (columnSum d L) L = 1)
    (_h0 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (_h1 : carry (nextColumns (nextColumns (columnSum d L) L)
      (L + 1)) (L + 1) = 0)
    (_h2 : carry (nextColumns (nextColumns
      (nextColumns (columnSum d L) L) (L + 1)) (L + 1)) (L + 1) = 0)
    (_hpal : Palindrome (step (step (step (step (orbit 196 t)))))),
    8 ≤ L ∧ nextColumns (columnSum d L) L 3 = 9 ∧
      columnSum d L 3 = 8)

#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth.canonical1000_fourth_class_of_two_nines
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFutureFourth.actual196_fourth_eq_eight
