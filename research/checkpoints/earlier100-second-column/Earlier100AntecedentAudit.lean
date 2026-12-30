import P196.Direct196Nongrowth.Earlier100AntecedentObstruction
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.Earlier100AntecedentObstruction
set_option autoImplicit false
set_option Elab.async false
example (q : Nat → Nat) (N : Nat) (ha : Admissible N q) :
    ¬ (3 ≤ (iterPairs q N 4).1 ∧
      (iterPairs q N 4).2 0 = 14 ∧ (iterPairs q N 4).2 1 = 8 ∧
      (iterPairs q N 4).2 2 = 9) :=
  no_four_step_prefix_fourteen_eight_nine q N ha
#print axioms no_four_step_prefix_fourteen_eight_nine
