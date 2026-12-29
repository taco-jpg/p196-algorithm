import P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000FiveSevenFourSevenColumnObstruction

set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hp : SevenPrefix q L) :
    13 ≤ L :=
  seven_prefix_width_ge_thirteen q L ha hp

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hp : SevenPrefix (nextColumns q L) (nextWidth q L)) :
    12 ≤ L ∧
    (carry q L = 0 ∧ nextWidth q L = L ∧
      q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L - 1) = 1 ∧ carry q (L - 2) = 1 ∧
      carry q (L - 3) = 1) ∧
    (q 3 = 15 ∧ q 4 = 6 ∧ q 5 = 6 ∧ q 6 = 0 ∧
      carry q 4 = 1 ∧ carry q 5 = 0 ∧ carry q 6 = 0 ∧ carry q 7 = 0 ∧
      carry q (L - 4) = 0 ∧ carry q (L - 5) = 0 ∧
      carry q (L - 6) = 0 ∧ carry q (L - 7) = 0) :=
  seven_prefix_inverse q L ha hp

example
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    ¬ SevenPrefix (iterPairs q L 2).2 (iterPairs q L 2).1 :=
  no_two_step_seven_prefix q L ha

example
    (n : Nat) (hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n 2) d L) :
    ¬ SevenPrefix (columnSum d L) L :=
  numeric_two_step_no_seven_prefix n hn d L hd

example
    (T : Nat) (hT : 2 ≤ T) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 T) d L) :
    ¬ SevenPrefix (columnSum d L) L :=
  actual196_after_two_no_seven_prefix T hT d L hd

#print axioms seven_prefix_width_ge_thirteen
#print axioms seven_prefix_inverse
#print axioms no_two_step_seven_prefix
#print axioms numeric_two_step_no_seven_prefix
#print axioms actual196_after_two_no_seven_prefix
