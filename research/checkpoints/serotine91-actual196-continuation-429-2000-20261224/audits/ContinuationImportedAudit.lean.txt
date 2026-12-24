import P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000

open Lychrel196
open P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000
set_option autoImplicit false

example (k : Nat) (hk0 : 0 < k) (hk1 : k ≤ 1571) :
    let n := orbit 89245963601372041747856135693294619293235757891515622088801406153251208201472942160486820697456469702859505134917510280215136159310888132651409984752239302540328752166875605028201637943298 k
    let L := DecimalQuantitativeMass.decimalLength n
    ¬ (((n / 10 ^ 0) % 10 + (n / 10 ^ (L - 1 - 0)) % 10) = 1 ∧
      ((n / 10 ^ 1) % 10 + (n / 10 ^ (L - 1 - 1)) % 10) = 7 ∧
      ((n / 10 ^ 2) % 10 + (n / 10 ^ (L - 1 - 2)) % 10) = 15 ∧
      (((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 10 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 11 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 14)) :=
  literal_start_no_1715_neighbors k hk0 hk1

#print axioms P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000.literal_start_no_1715_neighbors

example (hanchor : orbit 196 429 = 89245963601372041747856135693294619293235757891515622088801406153251208201472942160486820697456469702859505134917510280215136159310888132651409984752239302540328752166875605028201637943298)
    (t : Nat) (ht0 : 430 ≤ t) (ht1 : t ≤ 2000) :
    let n := orbit 196 t
    let L := DecimalQuantitativeMass.decimalLength n
    ¬ (((n / 10 ^ 0) % 10 + (n / 10 ^ (L - 1 - 0)) % 10) = 1 ∧
      ((n / 10 ^ 1) % 10 + (n / 10 ^ (L - 1 - 1)) % 10) = 7 ∧
      ((n / 10 ^ 2) % 10 + (n / 10 ^ (L - 1 - 2)) % 10) = 15 ∧
      (((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 10 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 11 ∨
       ((n / 10 ^ 3) % 10 + (n / 10 ^ (L - 1 - 3)) % 10) = 14)) :=
  anchored_actual196_no_1715_neighbors hanchor t ht0 ht1

#print axioms P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000.anchored_actual196_no_1715_neighbors
