import P196Research70.BSharpFrontierTime

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

example (t m : Nat) (d : Nat → Nat) (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    113 ≤ t ∧ t % 6 = 5 :=
  P196Research70.BSharpFrontierTime.actual196_sharp_frontier_time
    t m d ht hcan hp hc hpal

#print axioms P196Research70.BSharpFrontierTime.actual196_sharp_frontier_time
