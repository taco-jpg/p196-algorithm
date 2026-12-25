import P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor

open Lychrel196
open P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor
set_option autoImplicit false

example (t : Nat) (ht0 : 430 ≤ t) (ht1 : t ≤ 2000) :
    let n := orbit 196 t
    let L := DecimalQuantitativeMass.decimalLength n
    ¬ (((n / 10 ^ 0) % 10 + (n / 10 ^ (L - 1 - 0)) % 10) = 1 ∧
      ((n / 10 ^ 1) % 10 + (n / 10 ^ (L - 1 - 1)) % 10) = 7 ∧
      ((n / 10 ^ 2) % 10 + (n / 10 ^ (L - 1 - 2)) % 10) = 15 ∧
      (((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 10 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 11 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 14)) :=
  actual196_no_1715_neighbors_430_to_2000 t ht0 ht1

#print axioms P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor.actual196_no_1715_neighbors_430_to_2000
