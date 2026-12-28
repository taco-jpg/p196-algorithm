import P196.Direct196Nongrowth.FifteenTwoZeroObstruction

open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.FifteenTwoZeroObstruction

set_option autoImplicit false

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q)
    (hWidth : 3 ≤ nextWidth q N)
    (h0 : nextColumns q N 0 = 15)
    (h1 : nextColumns q N 1 = 2)
    (h2 : nextColumns q N 2 = 0) : False := by
  exact no_output_fifteen_two_zero q N hq hWidth h0 h1 h2

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 3 ≤ L) :
    ¬ (columnSum d L 0 = 15 ∧ columnSum d L 1 = 2 ∧
      columnSum d L 2 = 0) := by
  exact numeric_after_one_no_fifteen_two_zero n t hn ht d L hd hL

#print axioms no_output_fifteen_two_zero
#print axioms numeric_after_one_no_fifteen_two_zero
